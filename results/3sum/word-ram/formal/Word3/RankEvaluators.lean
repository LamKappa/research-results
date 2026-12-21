import Word3.RankExtend
import Word3.RankChecked

/-! An evaluator consumes the resident state in place. It is charged
for the actual path, writes its answer in slot zero, and must preserve
the prefix labels, IDs, metadata, shift table and the scan registers.
Only the two external evaluator programs need a global width premise.
-/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Partition ScanRam
variable {p k a b c a' b' f s w r j : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {P : Plan p J.dim a (b+c)} {Q : Plan p J.dim a' b'}
variable {m u v I : Store}

def locked (J : Job p k) (m u : Store) := ∀ i, J.static i → u i = m i

def intact (J : Job p k) (m u : Store) := Partition.preserve m u ∧ J.locked m u

theorem locked.trans (hm : J.locked m u) (hu : J.locked u v) : J.locked m v :=
  fun i hi => (hu i hi).trans (hm i hi)

theorem intact.trans (hm : J.intact m u) (hu : J.intact u v) : J.intact m v :=
  ⟨hm.1.trans hu.1,hm.2.trans hu.2⟩

theorem locked.control (h : J.locked m u) (reg : J.Regions s w) :
    J.unchanged m u ∧
      (∀ i, i = header k+12 ∨ header k+33 ≤ i ∧ i < reps k → u i = m i) := by
  have ord := reg.order
  exact ⟨fun i hi => h _ (by unfold inputSlot at hi;unfold static;omega),
    fun i hi => h _ (by unfold static;omega)⟩

theorem locked.state (h : J.locked m u) (valid : J.Valid) (reg : J.Regions s w)
    (hm : J.State b c P m) : J.State b c P u := hm.move valid reg h

def score (J : Job p k) (I : Store) (r s w : ℕ) (e : Evaluation) (j v : ℕ) (m : Store) :=
  ∃ out t, Run I r s w e.code m out t ∧ t ≤ e.price j ∧ out 0 = ↑v ∧ J.intact m out

def first (p n : ℕ) : Evaluation :=
  ⟨collisionCode p,fun _ => (54*p+451)*(2*n)+618⟩

def second (p k n d : ℕ) [Fact p.Prime] : Evaluation :=
  ⟨BinData.bucketCodeAll p k,fun _ => BinData.timeCoeff p k*((n+1)*d^k)⟩

theorem first_run (I : Store) (r : ℕ) (valid : J.Valid) (fit : J.Amount s w)
    (state : J.State b c P m) (ordinal : m 6 = j) (hj : j < J.H)
    (href : P.Refines Q (J.row j)) :
    J.score I r s w (first p J.n) j (J.D.collision Q) m := by
  have reg := fit.toFits.regions valid
  have ord := reg.order
  obtain ⟨x,y,z,receipt⟩ := state.available valid fit
  have info := receipt.checks
  have sizes := info.lengths
  have input : Partition.supplied J.D J.shared (J.left x) (J.right y) (2*k) m :=
    ⟨(receipt.read j hj).a.resident,(receipt.read j hj).b.resident,
      fun i hi => ⟨(receipt.read i hi).a.entry,(receipt.read i hi).b.entry⟩⟩
  have check : Partition.Prepared J.D P J.shared (J.left x) (J.right y) (2*k) s w :=
    ⟨info.setA,info.setB,info.Aok.keys,info.Bok.keys,info.Aok.descriptor,info.Bok.descriptor,
      info.Aok.pos,info.Bok.pos,info.endRows,fit.width,fit.pwidth,
      (Nat.add_le_add (Nat.pow_le_pow_left sizes.1 _) (Nat.pow_le_pow_left sizes.2.1 _)).trans
        fit.pair⟩
  obtain ⟨out,run,hval,keep,stable⟩ := both I r check input hj ordinal href
  refine ⟨_,_,run,?_,hval,keep,fun i hi => stable _ (by unfold static at hi;omega)
    (Or.inl (by change i < J.tmp;unfold static at hi;omega))⟩
  rw [collision_ticks]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

theorem second_run (I : Store) (r : ℕ) (valid : J.Valid) (fit : J.Amount s w)
    (state : J.State b c P m) (ordinal : m 6 = j) (hj : j < J.H)
    (href : P.Refines Q (J.row j)) :
    J.score I r s w (second p k J.n J.dim) j (J.D.bucket Q k) m := by
  have reg := fit.toFits.regions valid
  have ord := reg.order
  obtain ⟨x,y,z,receipt⟩ := state.available valid fit
  obtain ⟨out,t,run,cost,hval,stable⟩ := BinData.run_three I r receipt.checks valid.rank hj
    (receipt.read j hj) ordinal href
  refine ⟨_,_,run,cost.trans receipt.checks.resources.1,hval,
    (fun i hi hu => stable i (Or.inl ⟨hi,hu⟩)),?_⟩
  intro i hi
  apply stable
  unfold static at hi
  unfold shared
  dsimp only
  omega

def resident (J : Job p k) (origin : Store) : Payload where
  data := J.locked origin
  frame := by
    intro m u h he i hi
    exact (he i (by unfold static header at hi;omega)).trans (h _ hi)

theorem checked_score {e : Evaluation} {R : Checks (Index p J.dim (2*k))}
    {T : Test (Index p J.dim (2*k))} {mask : Index p J.dim (2*k) → Prop}
    (valid : J.Valid) (fit : J.Amount s w) (hm : J.State b c P m)
    (f₀ : m (header k+12) = f)
    (run : ∀ j < J.H, mask (FieldRam.atRow p J.dim (2*k) j) → ∀ u,
      J.State b c P u → u (header k+12) = f → u 6 = j → Word3.Ram.Fits w u →
        J.score I r s w e j (T.value (FieldRam.atRow p J.dim (2*k) j)) u) :
    CheckedEvaluates (menuContext p J.dim (2*k) R (J.resident m)) I r s w e T mask := by
  intro j hj hmask u hu header
  have reg := fit.toFits.regions valid
  have he : J.locked m u := header.data
  have ht := ((he.control reg).2 _ (Or.inl rfl)).trans f₀
  obtain ⟨out,time,rr,hc,read,frame⟩ := run j hj hmask u (he.state valid reg hm) ht header.curr hu
  exact ⟨_,_,rr,hc,read,he.trans frame.2,frame.1⟩

end Word3.Rank.Deploy.Job
