import Word3.RankRawMove

/-! Read-only addresses in the original five-array input encoding. The
source weights occupy their own padded spans and are skipped here. -/

namespace Word3.Rank.Raw
open Word3.Ram Word3.Carry DotRam BatchRam
variable {x : Instance} {p b d a L R n κ h : ℕ} {m u : Store}

theorem pad_own (v : Fin L → ℤ) (i : Fin L) : Instance.pad v i.val = v i := by
  simp [Instance.pad,i.isLt]

theorem tape_A (hx : Admissible x n κ h) (i : Fin x.a) :
    x.tape n (4+i.val) = x.A i := by
  rw [Nat.add_comm]
  have ha := i.isLt.trans_le hx.lengthA
  simp [Instance.tape,ha,pad_own]

theorem tape_B (hx : Admissible x n κ h) (i : Fin x.b) :
    x.tape n (4+2*n+i.val) = x.B i := by
  have hl := i.isLt.trans_le hx.lengthB
  rw [show 4+2*n+i.val = 2*n+i.val+4 by omega,Instance.tape]
  rw [ite_eq_right (by omega : ¬2*n+i.val<n),ite_eq_right (by omega : ¬2*n+i.val<2*n),
    ite_eq_left (by omega : 2*n+i.val<3*n),Nat.add_sub_cancel_left,pad_own]

theorem tape_C (_hx : Admissible x n κ h) (i : Fin x.c) :
    x.tape n (4+2*n+2*n+i.val) = x.C i := by
  rw [show 4+2*n+2*n+i.val = 4*n+i.val+4 by omega,Instance.tape]
  rw [ite_eq_right (by omega : ¬4*n+i.val<n),ite_eq_right (by omega : ¬4*n+i.val<2*n),
    ite_eq_right (by omega : ¬4*n+i.val<3*n),ite_eq_right (by omega : ¬4*n+i.val<4*n),
    Nat.add_sub_cancel_left,pad_own]

def total (x : Instance) : ℕ := x.a+x.b+x.c

def allVectors (p b M : ℕ) (x : Instance) (q : Pattern d) : Fin (total x) → Dig p (d+1) :=
  let D := signedData p x b M q
  Fin.append (Fin.append (D.x ∘ x.A) (D.y ∘ x.B)) (D.z ∘ x.C)

theorem matrix_append {xs : Fin L → Dig p d} {ys : Fin R → Dig p d}
    (h₁ : MatrixData m a xs) (h₂ : MatrixData m (a+L*d) ys) :
    MatrixData m a (Fin.append xs ys) := by
  intro i
  cases i using Fin.addCases with
  | left i => rw [Fin.val_castAdd,Fin.append_left]; exact h₁ i
  | right i =>
    rw [Fin.val_natAdd,Fin.append_right,Nat.add_mul,← Nat.add_assoc]
    exact h₂ i

theorem move_matrix {xs : Fin L → Dig p d} (h₁ : MatrixData m a xs)
    (h₂ : ∀ j, a ≤ j → j < a+L*d → u j = m j) :
    MatrixData u a xs := by
  intro i l
  have hh := Nat.mul_le_mul_right d i.isLt
  rw [Nat.succ_mul] at hh
  exact (h₂ _ (by omega) (by omega)).trans (h₁ i l)

theorem total_le (hx : Admissible x n κ h) : total x ≤ 3*n := by
  have := hx.lengthA
  have := hx.lengthB
  have := hx.lengthC
  unfold total
  omega

def prepare (p b κ q : ℕ) : Code :=
  .seq (setShift κ) <|
  next (.bin 1 .add 1 1) <|
  .seq (startA b q) <|
  .seq (segment p) <|
  .seq (reset 2) <|
  .seq (segment p) <|
  .seq (startC q) <|
  .seq (segment p) (storeCount q)

def readTicks (κ D N : ℕ) := 17*κ + N*(D*224+126)+472

end Word3.Rank.Raw
