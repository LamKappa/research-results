import Word3.RankBatchRam

/-! A second fixed loop visits the rows of a matrix of coefficients.
The destination is in row-major order and every dot product is computed
on the same machine, with one output word per row and input record. -/

namespace Word3.Rank.ProductsRam
open Word3.Ram DotRam BatchRam
variable {p n d t a b c s w : ℕ} [hp : Fact p.Prime] {m u : Store}

def body (p : ℕ) : Code :=
  .seq (.atom (.copy 0 14))
    (.seq (.atom (.copy 11 15))
      (.seq (BatchRam.program p)
        (.seq (.atom (.bin 9 .add 9 10))
              (.atom (.bin 13 .sub 13 16)))))

def program (p : ℕ) : Code := .loop 13 (body p)

structure Args (m : Store) (a b c d n t : ℕ) : Prop where
  key : m 9 = b
  width : m 10 = d
  dest : m 12 = c
  rows : m 13 = t
  matrix : m 14 = a
  count : m 15 = n
  one : m 16 = 1

def Untouched (m u : Store) (c l : ℕ) : Prop :=
  ∀ j, 17 ≤ j → (j < c ∨ c+l ≤ j) → u j = m j

omit hp in
theorem Untouched.block {x : Dig p d} (h : Untouched m u c n) (ha : 17 ≤ a)
    (hle : a+d ≤ c) (hx : Block m a x) : Block u a x :=
  fun i => (h _ (by omega) (Or.inl (by omega))).trans (hx i)

omit hp in
theorem Untouched.records {xs : Fin n → Dig p d} (h : Untouched m u c t)
    (ha : 17 ≤ a) (hle : a+n*d ≤ c) (hx : MatrixData m a xs) : MatrixData u a xs := by
  intro i
  have hi := Nat.mul_le_mul_right d i.isLt
  rw [Nat.succ_mul] at hi
  exact h.block (by omega) (by omega) (hx i)

theorem row_run (I : Store) (r : ℕ) (hs : s ≤ w) (hw : p*p ≤ w)
    (xs : Fin n → Dig p d) (y : Dig p d) (ha : 17 ≤ a) (hb : 17 ≤ b)
    (ha' : a+n*d ≤ c) (hb' : b+d ≤ c) (hc : c+n ≤ s) (ht : t+1 ≤ w)
    (hm : Args m a b c d n (t+1)) (hx : MatrixData m a xs) (hy : Block m b y) :
    ∃ out, Run I r s w (body p) m out (n*(139*d+143)+71) ∧
      Untouched m out c n ∧ Args out a (b+d) (c+n) d n t ∧
      ∀ i, out (c+i.val) = ↑(∑ j, xs i j*y j).val := by
  let m₁ := set m 0 a
  let m₂ := set m₁ 11 n
  have r₁ : Run I r s w (.atom (.copy 0 14)) m m₁ 16 :=
    atom_value (i := .copy 0 14) (z := ↑a) (by simp [Instr.access];omega)
      hm.matrix (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.copy 11 15)) m₁ m₂ 16 :=
    atom_value (i := .copy 11 15) (z := ↑n) (by simp [Instr.access];omega)
      (by simp [Instr.value,m₁,Ram.set,hm.count]) (by rw [Int.natAbs_natCast];omega)
  have prep (j) (hj : 13 ≤ j) : m₂ j = m j :=
    (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))
  have init : Header m₂ a b c d n := by
    constructor <;> simp [m₂,m₁,Ram.set,hm.key,hm.width,hm.dest]
  have pre : Untouched m m₂ c n := fun _ hj _ => prep _ (by omega)
  obtain ⟨v,r₃,h₃,hreg,hres⟩ := batch I r hs hw xs y (by omega) (by omega)
    ha' hb' hc init (pre.records ha ha' hx) (pre.block hb hb' hy)
  let m₄ := set v 9 (↑(b+d) : ℤ)
  let m₅ := set m₄ 13 t
  have after (j) (lo : 13 ≤ j) (hi : j < c) : v j = m j :=
    (h₃ _ lo (Or.inl hi)).trans (prep _ lo)
  have r₄ : Run I r s w (.atom (.bin 9 .add 9 10)) v m₄ 16 :=
    atom_value (i := .bin 9 .add 9 10) (z := ↑(b+d)) (by simp [Instr.access];omega)
      (by rw [Instr.value,hreg.key,hreg.width,Op.eval];omega)
      (by rw [Int.natAbs_natCast];omega)
  have hrows : m₄ 13 = ↑(t+1) := (set_ne _ _ (by decide)).trans
    ((after 13 (by decide) (by omega)).trans hm.rows)
  have hone : m₄ 16 = 1 := (set_ne _ _ (by decide)).trans
    ((after 16 (by decide) (by omega)).trans hm.one)
  have r₅ : Run I r s w (.atom (.bin 13 .sub 13 16)) m₄ m₅ 16 :=
    atom_value (i := .bin 13 .sub 13 16) (z := ↑t) (by simp [Instr.access];omega)
      (by rw [Instr.value,hrows,hone,Op.eval];omega) (by rw [Int.natAbs_natCast];omega)
  have outside (j) (hj : 14 ≤ j) : m₅ j = v j :=
    (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))
  refine ⟨m₅,?_,?_,?_,fun i => (outside _ (by omega)).trans (hres i)⟩
  · have prog := Run.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ r₅)))
    rw [show n*(139*d+143)+71 = 16+(16+(n*(139*d+143)+3+(16+16+1)+1)+1)+1 by omega]
    exact prog
  · intro j hj he
    exact (outside j (by omega)).trans
      ((h₃ j (by omega) he).trans (prep _ (by omega)))
  · refine ⟨?_,?_,?_,set_same _ _ _,?_,?_,?_⟩
    · simp [m₅,m₄,Ram.set]
    · simp [m₅,m₄,Ram.set,hreg.width]
    · simp [m₅,m₄,Ram.set,hreg.dest]
    · exact (outside _ (by decide)).trans ((after _ (by decide) (by omega)).trans hm.matrix)
    · exact (outside _ (by decide)).trans ((after _ (by decide) (by omega)).trans hm.count)
    · exact (set_ne _ _ (by decide)).trans hone


theorem all_rows (I : Store) (r : ℕ) (hs : s ≤ w) (hw : p*p ≤ w)
    (xs : Fin n → Dig p d) (ys : Fin t → Dig p d) (ha : 17 ≤ a) (hb : 17 ≤ b)
    (ha' : a+n*d ≤ c) (hb' : b+t*d ≤ c) (hc : c+t*n ≤ s) (ht : t ≤ w)
    (hm : Args m a b c d n t) (hx : MatrixData m a xs) (hy : MatrixData m b ys) :
    ∃ out, Run I r s w (program p) m out (t*(n*(139*d+143)+75)+3) ∧
      Untouched m out c (t*n) ∧ Args out a (b+t*d) (c+t*n) d n 0 ∧
      ∀ j i, out (c+j.val*n+i.val) = ↑(∑ k, xs i k*ys j k).val := by
  induction t generalizing m b c with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,Nat.zero_add]
    exact ⟨m,.stop (by omega) (by simpa using hm.rows),fun _ _ _ => rfl,hm,fun j => j.elim0⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hb' hc
    have hy0 : Block m b (ys 0) := by simpa using hy 0
    obtain ⟨mid,rr,hf,reg,hres⟩ := row_run I r hs hw xs (ys 0) ha hb ha' (by omega)
      (by omega) ht hm hx hy0
    have htail : MatrixData mid (b+d) (Fin.tail ys : Fin t → Dig p d) := by
      intro j
      have hle := Nat.mul_le_mul_right d j.isLt
      rw [Nat.succ_mul] at hle
      apply hf.block (by omega) (by omega)
      rw [show b+d+j.val*d = b+j.succ.val*d by rw [Fin.val_succ,Nat.succ_mul];omega]
      exact hy j.succ
    obtain ⟨out,rr',hf',reg',hres'⟩ := ih (Fin.tail ys) (by omega) (by omega)
      (by omega) (by omega) (by omega) reg (hf.records ha ha' hx) htail
    refine ⟨out,?_,?_,?_,?_⟩
    · rw [Nat.succ_mul,show t*(n*(139*d+143)+75)+(n*(139*d+143)+75)+3 =
        n*(139*d+143)+71+(t*(n*(139*d+143)+75)+3)+4 by omega]
      have hrun := Run.next (i := 13) (by omega : 13 < s) (by rw [hm.rows];omega : m 13 ≠ 0) rr rr'
      exact hrun
    · rw [Nat.succ_mul]
      intro i hi he
      exact (hf' _ hi (by omega)).trans (hf _ hi (by omega))
    · rw [Nat.succ_mul, Nat.succ_mul,show b+(t*d+d) = b+d+t*d by omega,
        show c+(t*n+n) = c+n+t*n by omega]
      exact reg'
    intro j i
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero,Nat.zero_mul,Nat.add_zero]
      exact (hf' _ (by omega) (Or.inl (by omega))).trans (hres i)
    | succ j =>
      rw [show c+j.succ.val*n = c+n+j.val*n by rw [Fin.val_succ,Nat.succ_mul];omega]
      exact hres' j i

end Word3.Rank.ProductsRam
