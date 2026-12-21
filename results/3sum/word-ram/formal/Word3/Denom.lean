import Word3.Kron
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp

/-! Clear a fixed finite matrix over the rationals once. No guarantee
about individually short fractions is used. -/
namespace Word3.Denom
open scoped Classical
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y] {r : ℕ}

theorem clear (x : I → ℚ) : ∃ d : ℕ, 0 < d ∧
    ∃ z : I → ℤ, ∀ i, (z i : ℚ) = (d:ℚ) * x i := by
  let den := fun i => (x i).den
  refine ⟨∏ i, den i, Finset.prod_pos (fun i _ => (x i).den_pos),
    fun i => (x i).num * ((∏ j ∈ Finset.univ.erase i, den j : ℕ) : ℤ), ?_⟩
  intro i
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h : ((x i).num : ℚ) = (den i : ℚ) * x i := by
    have hd : (den i : ℚ) ≠ 0 := by exact_mod_cast (x i).den_nz
    rw [mul_comm]
    exact (div_eq_iff hd).mp (Rat.num_div_den (x i))
  push_cast
  rw [h]
  ring

theorem clear2 (x : I → X → ℚ) : ∃ d : ℕ, 0 < d ∧
    ∃ z : I → X → ℤ, ∀ i j, (z i j : ℚ) = (d:ℚ) * x i j := by
  obtain ⟨d,hd,y,h⟩ := clear (Function.uncurry x)
  exact ⟨d,hd,Function.curry y,fun i j => h (i,j)⟩

variable [DecidableEq Y]

def pad (e : X ↪ Y) (f : X → ℤ) (y : Y) : ℤ :=
  ∑ i, if e i = y then f i else 0

omit [Fintype Y] in
theorem pad_at (e : X ↪ Y) (f : X → ℤ) (x : X) :
    pad e f (e x) = f x := by simp [pad]

omit [Fintype Y] in
theorem pad_zero (e : X ↪ Y) (f : X → ℤ) {y : Y} (h : ∀ x, e x ≠ y) :
    pad e f y = 0 := Finset.sum_eq_zero (fun i _ => ite_eq_right (h i))

theorem pad_mul (e : X ↪ Y) (f : X → ℤ) (g : Y → ℤ) :
    (∑ y, g y * pad e f y) = ∑ i, g (e i) * f i := by
  simp only [pad, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

omit [Fintype Y] in
theorem pad_bounded (e : X ↪ Y) {f : X → ℤ} {V : ℕ}
    (h : ∀ i, (f i).natAbs ≤ V) (y : Y) : (pad e f y).natAbs ≤ V := by
  by_cases hh : ∃ x, e x = y
  · obtain ⟨x,rfl⟩ := hh
    rw [pad_at]
    exact h x
  · rw [pad_zero _ _ (fun i he => hh ⟨i,he⟩)]
    exact Nat.zero_le V

end Word3.Denom
