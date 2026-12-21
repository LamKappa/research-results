import Word3.RankIDCommit

/-! Sequential use of one temporary array by all three sides. ID slots
are disjoint even when one or more lists are empty. -/

namespace Word3.Rank.Deploy
open Word3.Ram Partition DotRam Collision
variable {p k a b c a' b' j s w t : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m u : Store} {P : Plan p J.dim a (b+c)}
variable {Q : Plan p J.dim a' b'}

namespace Job

theorem row_end (reg : J.Regions s w) (hj : j < J.H) :
    rowBase J.shared j + J.shared.stride ≤ J.ids := by
  change J.rows+j*J.total+J.total ≤ J.ids
  rw [Nat.add_assoc,← Nat.succ_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _).trans reg.rowEnd

theorem read_later {R : Side ℤ} {x : ℤ → Dig p J.dim}
    (reg : J.Regions s w) (hj : j < J.H)
    (ok : BinData.Conditions J.shared R P x J.digits t k s w)
    (h : BinData.ResidentInput m J.shared R x (J.row j) J.digits t j)
    (ht : J.ids ≤ R.loc.tags) (ho : R.loc.tags ≤ R.loc.positions)
    (he : ∀ i, 22 ≤ i → i < J.tmp → i < J.ids ∨ R.loc.tags ≤ i → u i = m i) :
    BinData.ResidentInput u J.shared R x (J.row j) J.digits t j := by
  have h1 := ok.header
  have h2 := ok.descriptor.header
  have h3 := ok.descriptor.tagsEnd
  have h4 := ok.descriptor.posEnd
  change R.loc.tags + R.loc.len ≤ J.tmp at h3
  change R.loc.positions + R.loc.len ≤ J.tmp at h4
  have ord := reg.order
  have hl := R.length
  have hs (i) (hi : 22 ≤ i) (hu : i < J.ids) := he i hi (by omega) (Or.inl hu)
  refine ⟨⟨?_,data_move h.resident.keys (fun i hi hu => he _ (by omega) (by omega) (by omega)),
    data_move h.resident.positions (fun i hi hu => he _ (by omega) (by omega) (by omega))⟩,
    (hs _ (by decide) (by omega)).trans h.dim,(hs _ (by decide) (by omega)).trans h.digitPtr,?_,?_⟩
  · obtain ⟨r,n,d,x,y,z⟩ := h.resident.placed
    constructor <;> apply Eq.trans (hs _ (by omega) (by omega)) <;> assumption
  · intro i hi l
    have hr : R.pos i < J.total := ok.pos i hi
    have ha := Nat.mul_le_mul_right J.dim hr
    rw [Nat.succ_mul] at ha
    have hd := reg.digitsEnd
    exact (hs _ (by omega) (by omega)).trans (h.digits i hi l)
  · intro i hi
    have hr := ok.pos i hi
    have h₀ : 22 ≤ rowBase J.shared j :=
      ok.descriptor.matrix.trans (Nat.le_add_right _ _)
    have hh := row_end reg hj
    exact (hs _ (by omega) (by omega)).trans (h.entry i hi)

def rebuild (p : ℕ) : Code := .seq (commit p 25) (.seq (commit p 28) (commit p 31))
def rebuildTicks (p n : ℕ) := 3*commitTicks p n+2

theorem commit_bound {n l : ℕ} (p : ℕ) (h : l ≤ n) :
    commitTicks p l ≤ commitTicks p n := by
  have := Nat.mul_le_mul_right p h
  unfold commitTicks sideTicks Partition.price
  omega

theorem rebuild_run (I : Store) (r : ℕ) (valid : J.Valid) (fit : J.Amount s w)
    (state : J.State b c P m) (ordinal : m 6 = j) (hj : j < J.H)
    (href : P.Refines Q (J.row j)) :
    ∃ out time, Run I r s w (rebuild p) m out time ∧ time ≤ rebuildTicks p J.n ∧
      J.Classes Q out ∧ Partition.preserve m out ∧
      (∀ i, 22 ≤ i → i < J.tmp → i < J.ids ∨ J.positions ≤ i → out i = m i) := by
  have reg := fit.toFits.regions valid
  have ord := reg.order
  have size := reg.idEnd
  have hrow : rowBase J.shared j + J.shared.stride ≤ J.tmp := (row_end reg hj).trans (by omega)
  have ha := (primaries_length J.x.A).trans valid.admissible.lengthA
  have hb := (primaries_length J.x.B).trans valid.admissible.lengthB
  have hc := (primaries_length J.x.C).trans valid.admissible.lengthC
  obtain ⟨x,y,z,received⟩ := state.available valid fit
  obtain ⟨ia,ib,ic⟩ := received.read j hj
  have check := received.checks
  obtain ⟨ma,ta,ra,ca,ka,pa,fa⟩ :=
    commit_run I r check.Aok ia ordinal hrow href
  have ba : (J.left x).loc.len ≤ J.n := ha
  have bb : (J.right y).loc.len ≤ J.n := hb
  have bc : (J.target z).loc.len ≤ J.n := hc
  change ∀ i, 22 ≤ i → i < J.tmp → i < J.ids ∨ J.ids + (J.left x).loc.len ≤ i →
    ma i = m i at fa
  have ib' := read_later (u := ma) reg hj check.Bok ib
    (by change J.ids ≤ J.ids+J.n;omega)
    (by change J.ids+J.n ≤ J.positions+J.n;omega)
    (fun i hi hu he => fa i hi hu (by change i < J.ids ∨ J.ids+J.n ≤ i at he;omega))
  obtain ⟨mb,tb,rb,cb,kb,pb,fb⟩ :=
    commit_run I r check.Bok ib' ((pa _ (by decide) (by decide)).trans ordinal) hrow href
  change ∀ i, 22 ≤ i → i < J.tmp → i < J.ids+J.n ∨ J.ids+J.n+(J.right y).loc.len ≤ i →
    mb i = ma i at fb
  have ic' := read_later (u := mb) reg hj check.Cok ic
    (by change J.ids ≤ J.ids+2*J.n;omega)
    (by change J.ids+2*J.n ≤ J.positions+2*J.n;omega)
    (by
      intro i hi hu he
      change i < J.ids ∨ J.ids+2*J.n ≤ i at he
      exact (fb i hi hu (by omega)).trans (fa i hi hu (by omega)))
  obtain ⟨out,tc,rc,cc,kc,pc,fc⟩ :=
    commit_run I r check.Cok ic' (((pa.trans pb) _ (by decide) (by decide)).trans ordinal) hrow href
  change ∀ i, 22 ≤ i → i < J.tmp → i < J.ids+2*J.n ∨ J.ids+2*J.n+(J.target z).loc.len ≤ i →
    out i = mb i at fc
  refine ⟨_,_,.seq ra (.seq rb rc),?_,⟨?_,?_,kc⟩,(pa.trans pb).trans pc,?_⟩
  · have := ca.trans (commit_bound p ba)
    have := cb.trans (commit_bound p bb)
    have := cc.trans (commit_bound p bc)
    unfold rebuildTicks
    omega
  · apply ka.move
    intro i hi hu
    change J.ids ≤ i at hi
    change i < J.ids+(unique J.x.A).length at hu
    simp only [unique,List.length_map] at hu
    exact (fc _ (by omega) (by omega) (by omega)).trans (fb _ (by omega) (by omega) (by omega))
  · apply kb.move
    intro i hi hu
    change J.ids+J.n ≤ i at hi
    change i < J.ids+J.n+(unique J.x.B).length at hu
    simp only [unique,List.length_map] at hu
    exact fc i (by omega) (by omega) (by omega)
  exact fun i hi hu he => (fc i hi hu (by omega)).trans
    ((fb i hi hu (by omega)).trans (fa i hi hu (by omega)))

end Job
end Word3.Rank.Deploy
