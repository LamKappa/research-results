import DD.Scale.Walk

namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {E : Type}
def tally (w : E → ℚ) (F : Finset E) := ∑ i ∈ F, w i

def opt (w : E → ℚ) (left right : Finset E) :=
  if tally w left ≤ tally w right then left else right

/-- The cost at offset zero is used to seed a fixed-order scan. -/
def winner (w : E → ℚ) (A : ℕ → Finset E) : ℕ → Finset E
  | 0 => A 0
  | n+1 => opt w (A n) (winner w A n)

theorem precise (w : E → ℚ) (F : Finset E) :
    (tally w F:ℝ) = bill (fee w) F := by simp [tally,bill,fee]

theorem below (w : E → ℚ) (left right : Finset E) :
    bill (fee w) (opt w left right) ≤ bill (fee w) left ∧
    bill (fee w) (opt w left right) ≤ bill (fee w) right := by
  rw [←precise,←precise,←precise,opt];split
  · rename_i l;exact ⟨le_rfl,by exact_mod_cast l⟩
  · rename_i l;exact ⟨by exact_mod_cast (le_of_not_ge l),le_rfl⟩

theorem bound (w : E → ℚ) (A : ℕ → Finset E) {m n : ℕ} (h : m < n) :
    bill (fee w) (winner w A n) ≤ bill (fee w) (A m) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [winner]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with g|g
    · exact (below ..).2.trans (ih g)
    · rw [g];exact (below ..).1

theorem select (w : E → ℚ) (A : ℕ → Finset E) {n : ℕ} (h : 0 < n) :
    ∃ m < n, winner w A n = A m := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [winner,opt]; split
    · exact ⟨n,by omega,rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl|p
    · exact ⟨0,by decide,rfl⟩
    obtain ⟨i,x,c⟩ := ih p
    exact ⟨i,by omega,c⟩

theorem average (w : E → ℚ) (A : ℕ → Finset E) (W : ℕ)
    (z : 0 < W) {α f : ℝ} (a : 0 ≤ α)
    (y : ℕ → ℝ) (m : ∀ i < W, bill (fee w) (A i) ≤ α*(f+y i))
    (e : ∑ i ∈ range W, y i ≤ 4*f) :
    bill (fee w) (winner w A W) ≤ α*(1+4/(W:ℝ))*f := by
  have p := sum_le_sum (s:=range W) (fun i hi =>
    (bound w A (mem_range.mp hi)).trans (m i (mem_range.mp hi)))
  rw [sum_const,card_range,nsmul_eq_mul,←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at p
  have v : 0 < (W:ℝ) := by exact_mod_cast z
  refine le_of_mul_le_mul_left (p.trans ?_) v
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl e) a).trans (le_of_eq ?_)
  field_simp
end
end DD.Scale
