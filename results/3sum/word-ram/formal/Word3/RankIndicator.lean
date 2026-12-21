import Word3.RankBatchOrder

/-! Convert a type vector to an indicator vector by equality with the
packed type literal selected by the current matrix call. -/

namespace Word3.Rank.Deploy.Selector
open Word3.Ram DotRam
variable {a b v u n s w : ℕ} {m : Store}

structure Line (m : Store) (a b n v : ℕ) : Prop where
  src : m 0 = a
  dst : m 1 = b
  left : m 2 = n
  literal : m 3 = v
  one : m 4 = 1

def hit (u v : ℕ) : ℤ := if u = v then 1 else 0
def test : List Instr := [.load 14 0,.bin 14 .eq 14 3]
def update : List Instr := [.bin 0 .add 0 4,.bin 1 .add 1 4,.bin 2 .sub 2 4]
def step : Code := .seq (block test) (Raw.next (.store 1 14) (block update))
def sweep : Code := .loop 2 step

theorem step_run (I : Store) (r : ℕ) (hs : s ≤ w)
    (ha : 22 ≤ a) (ha' : a < s) (hb : 22 ≤ b) (hb' : b < s)
    (hn : n ≤ w) (regs : Line m a b (n+1) v) (src : m a = u) (hw : u ≤ w) :
    ∃ out, Run I r s w step m out 105 ∧ Line out (a+1) (b+1) n v ∧
      out b = hit u v ∧ ∀ i, (5 ≤ i ∧ i < 14) ∨ 22 ≤ i → i ≠ b → out i = m i := by
  let vs : List ℤ := [u,hit u v]
  have hw₁ : (hit u v).natAbs ≤ w := by
    unfold hit
    split
    · simp;omega
    · simp
  have ok : Ready I r s w m test vs := by
    simp only [Ready,test,vs,Instr.value,Instr.access,Instr.dest,Ram.set,Op.eval,regs.src,
      Int.toNat_natCast,src,Nat.reduceEqDiff,↓reduceIte,regs.literal,Int.natAbs_natCast,
      show (if (u:ℤ) = v then (1:ℤ) else 0) = hit u v by simp [hit],
      hw₁,true_and,and_true]
    omega
  let z := after m test vs
  have same (i) (hi : i ≠ 14) : z i = m i := after_fixed (by simp [test,Fixed];omega) _ _
  have h1 := (same _ (by decide)).trans regs.dst
  let y := set z b (hit u v)
  have wr : Run I r s w (.atom (.store 1 14)) z y 16 := by
    have rr := atom_value (I := I) (r := r) (s := s) (w := w) (m := z)
      (i := .store 1 14) (z := hit u v)
      (by simp only [Instr.access,h1,Int.toNat_natCast];omega) rfl hw₁
    simpa only [Instr.dest,h1,Int.toNat_natCast] using rr
  have low (i) (hi : i < 14) : y i = m i :=
    (set_ne _ _ (by omega)).trans (same _ (by omega))
  let us : List ℤ := [↑(a+1),↑(b+1),n]
  have ok₁ : Ready I r s w y update us := by
    simp only [Ready,update,us,Instr.value,Instr.access,Instr.dest,Ram.set,Op.eval,
      Nat.reduceEqDiff,↓reduceIte,low 0 (by decide),low 1 (by decide),low 2 (by decide),
      low 4 (by decide),regs.src,regs.dst,regs.left,regs.one,Int.natAbs_natCast,and_true]
    omega
  have late (i) (hi : 3 ≤ i) : after y update us i = y i :=
    after_fixed (by simp [update,Fixed];omega) _ _
  exact ⟨_,.seq (block_run ok) (.seq wr (block_run ok₁)),
    ⟨rfl,rfl,rfl,(late _ (by decide)).trans ((low _ (by decide)).trans regs.literal),
      (late _ (by decide)).trans ((low _ (by decide)).trans regs.one)⟩,
    (late _ (by omega)).trans (set_same _ _ _),fun i hi hne =>
      (late _ (by omega)).trans ((set_ne _ _ hne).trans (same _ (by omega)))⟩

theorem sweep_run (I : Store) (r : ℕ) (hs : s ≤ w)
    (ha : 22 ≤ a) (ha' : a+n ≤ b) (hb : b+n ≤ s)
    (regs : Line m a b n v) (src : Fin n → ℕ)
    (read : ∀ i : Fin n, m (a+i.val) = ↑(src i)) (hw : ∀ i, src i ≤ w) :
    ∃ out, Run I r s w sweep m out (n*109+3) ∧
      (∀ i : Fin n, out (b+i.val) = hit (src i) v) ∧ outside m out b n := by
  induction n generalizing a b m with
  | zero =>
    exact ⟨m,.stop (by omega) (by simpa using regs.left),fun i => i.elim0,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,ru,next,h0,fu⟩ :=
      step_run I r hs ha (by omega) (by omega) (by omega) (by omega) regs
        (by simpa using read 0 : m a = ↑(src 0)) (hw 0)
    have rows (i : Fin n) : u (a+1+i.val) = ↑(src i.succ) := by
      rw [fu _ (by omega) (by omega),show a+1+i.val=a+i.succ.val by simp;omega]
      exact read _
    obtain ⟨out,rr,hval,keep⟩ := ih (by omega) (by omega) (by omega)
      next (fun i => src i.succ) rows (fun i => hw _)
    rw [show (n+1)*109+3=105+(n*109+3)+4 by omega]
    refine ⟨_,.next (by omega) (by rw [regs.left];omega) ru rr,?_,
      fun _ hi hu => (keep _ hi (by omega)).trans (fu _ hi (by omega))⟩
    intro i
    cases i using Fin.cases with
    | zero => exact (keep.middle (i := b) (by omega) (by omega)).trans h0
    | succ i =>
      rw [Fin.val_succ,show b+(i.val+1)=b+1+i.val by omega]
      exact hval i

end Word3.Rank.Deploy.Selector
