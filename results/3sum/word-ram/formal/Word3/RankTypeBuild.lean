import Word3.RankTypeStep

namespace Word3.Rank.Deploy.TypeRead
open Word3.Ram DotRam BatchRam
variable {p d k s w a b n t : ℕ} [hp : Fact p.Prime] {m : Store}

def allTypes (p k : ℕ) := Code.loop 16 (oneType p k)

theorem allTypes_run (I : Store) (r : ℕ) (hs : s ≤ w) (hd : 0 < d)
    (ha : 60 ≤ a) (he : a+n*d ≤ b) (hb : b+n ≤ s) (ht : t ≤ w)
    (hw : p^k ≤ w) (hw' : p ≤ w)
    (x : Fin n → Dig p d) (reg : Next m d a b n t) (mem : MatrixData m a x) :
    ∃ out, Run I r s w (allTypes p k) m out (n*(k*121+145)+3) ∧
      (∀ i : Fin n, out (b+i.val) = ↑(value hd (x i) k t)) ∧ preserved m out b n := by
  induction n generalizing a b m with
  | zero =>
    simp only [allTypes,zero_mul,zero_add]
    exact ⟨m,.stop (by omega) (by simpa using reg.left),fun i => i.elim0,fun _ _ _ => rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul] at he
    have mem₀ : Block m a (x 0) := by simpa using mem 0
    obtain ⟨u,ru,hreg,hval,fu⟩ := oneType_run I r hs hd ha (by omega) (by omega) ht
      (by omega) hw hw' _ reg mem₀
    have mem' : MatrixData u (a+d) (Fin.tail x : Fin n → Dig p d) := by
      intro i l
      have hi := Nat.mul_le_mul_right d i.isLt
      rw [Nat.succ_mul] at hi
      rw [fu _ (by omega) (by omega)]
      have read := mem i.succ l
      rw [Fin.val_succ,Nat.succ_mul,
        show a+(i.val*d+d)=a+d+i.val*d by omega] at read
      exact read
    obtain ⟨out,rr,tail,fo⟩ := ih (by omega) (by omega) (by omega) _ hreg mem'
    rw [Nat.succ_mul,show n*(k*121+145)+(k*121+145)+3 =
      k*121+141 + (n*(k*121+145)+3) + 4 by omega]
    refine ⟨_,.next (by omega) (by rw [reg.left];omega) ru rr,?_,
      fun i hi hu => (fo _ hi (by omega)).trans (fu _ hi (by omega))⟩
    intro i
    cases i using Fin.cases with
    | zero => exact (fo b (by omega) (by omega)).trans hval
    | succ i =>
      rw [Fin.val_succ,show b+(i.val+1)=b+1+i.val by omega]
      exact tail i

end Word3.Rank.Deploy.TypeRead

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition TypeRead Packed BinData
variable {p k i s w a K reserve : ℕ} [hp : Fact p.Prime] {J : Job p k} {m u v : Store}

def unchangedExcept (m u : Store) (lo hi : ℕ) :=
  ∀ j, (5 ≤ j ∧ j < 14) ∨ (22 ≤ j ∧ j < 34) ∨ j=45 ∨ j=49 ∨ 60 ≤ j →
    j < lo ∨ hi ≤ j → u j = m j

theorem unchangedExcept.stable {lo hi : ℕ} (h : unchangedExcept m u lo hi)
    (reg : J.Regions s w) (base : J.types ≤ lo) : J.stored m u := by
  have ht := J.span_eq
  have ord := reg.order
  exact ⟨⟨fun _ hi hu => h _ (Or.inl ⟨hi,hu⟩) (by omega),fun _ hi =>
    h _ (by unfold static at hi;omega) (by unfold static at hi;omega)⟩,
    fun _ hi hu => h _ (by omega) (by omega)⟩

def typed (J : Job p k) (z : Frame J.dim (k+k)) (m : Store) :=
  ∀ i : Fin J.total, m (J.types+i.val) = ↑(pack (project z (J.all i)))

def typeStart (k : ℕ) : List Instr :=
  [.copy 0 49,.copy 15 (header k+36),.copy 16 23,.const 17 1,.copy 18 (header k+38)]

def typeBuild (p k : ℕ) := Code.seq (block (typeStart k)) (allTypes p (k+k))

def typePrice (J : Job p k) := J.total*((k+k)*121+145)+90

theorem typeBuild_run (I : Store) (r : ℕ) (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (cache : J.Cache m) (ptr : J.Pointers a K m) (ha : a ≤ J.h)
    (ordinal : m (header k+38) = i) (hi : i < J.coordinates)
    {z : Frame J.dim (k+k)}
    (hz : asFrame (BinData.digits cap.reg.dim (k+k) i) = some z) :
    ∃ out, Run I r s w (typeBuild p k) m out J.typePrice ∧ J.typed z out ∧
      unchangedExcept m out J.types J.weights := by
  have reg := cap.reg
  have ord := reg.order
  have ht := J.span_eq
  have hc := cap.steps
  have hA := cap.all valid ha
  have hw : J.types+J.total = J.weights := rfl
  have hk := valid.rank
  have hd := reg.digitsEnd
  have pw : p ≤ w := (Nat.le_self_pow (by omega : k+k ≠ 0) p).trans cap.pow
  let vs : List ℤ := [J.digits,J.types,J.total,1,i]
  have ok : Ready I r s w m (typeStart k) vs := by
    simp only [Ready,typeStart,vs,Instr.value,Instr.access,Instr.dest,Ram.set,
      ↓reduceIte,Nat.reduceEqDiff,Int.natAbs_natCast]
    simp [cache.directory.digits,cache.directory.stride,ptr.types,ordinal]
    omega
  let u := after m (typeStart k) vs
  have fu (j) (hj : (5 ≤ j ∧ j < 14) ∨ 22 ≤ j) : u j = m j :=
    after_fixed (by simp [typeStart,Fixed];omega) _ _
  have regs : Next u J.dim J.digits J.types J.total i :=
    ⟨rfl,rfl,rfl,rfl,rfl,(fu 45 (by decide)).trans cache.directory.dimension⟩
  have mem : BatchRam.MatrixData u J.digits J.all :=
    fun j l => (fu _ (by omega)).trans (cache.projections.values j l)
  obtain ⟨out,run,read,keep⟩ := allTypes_run (n := J.total) (d := J.dim) (a := J.digits)
    (b := J.types) (k := k+k) I r reg.short cap.reg.dim
    (by omega) (by omega) (by omega) (by omega : i ≤ w) cap.pow pw J.all regs mem
  refine ⟨_,run_lift (.seq (block_run ok) run) (by unfold typePrice;simp [typeStart];omega),
    ?_,fun _ hj he => (keep _ (by omega) (by omega)).trans (fu _ (by omega))⟩
  intro j
  have read' := read j
  rw [value,asFrame_iff.mp hz] at read'
  exact read'

end Word3.Rank.Deploy.Job
