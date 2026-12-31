import RP.SF165.Core.ClockDef
/-! Proof-side arithmetic for the large clock exponents. Bounding
a power never requires the kernel to normalize its exact numerator. -/
namespace R65.Clock

structure Bound (x l u : ℚ) : Prop where
  left : l ≤ x
  right : x ≤ u

namespace Bound
variable {x y l u a b c d : ℚ}

theorem exact (x : ℚ) : Bound x x x := ⟨le_rfl,le_rfl⟩
theorem mono (hx : Bound x l u) (h : c ≤ l ∧ u ≤ d) : Bound x c d :=
  ⟨h.1.trans hx.left,hx.right.trans h.2⟩
theorem le (hx : Bound x l u) (hy : Bound y a b) (h : u ≤ a) : x ≤ y :=
  hx.right.trans (h.trans hy.left)
theorem add (hx : Bound x l u) (hy : Bound y a b) : Bound (x+y) (l+a) (u+b) :=
  ⟨add_le_add hx.left hy.left,add_le_add hx.right hy.right⟩
theorem sub (hx : Bound x l u) (hy : Bound y a b) : Bound (x-y) (l-b) (u-a) :=
  ⟨sub_le_sub hx.left hy.right,sub_le_sub hx.right hy.left⟩
theorem mul (hx : Bound x l u) (hy : Bound y a b) (h : 0 ≤ l ∧ 0 ≤ a) :
    Bound (x*y) (l*a) (u*b) :=
  ⟨mul_le_mul hx.left hy.left h.2 (h.1.trans hx.left),
    mul_le_mul hx.right hy.right (h.2.trans hy.left) (h.1.trans (hx.left.trans hx.right))⟩
theorem div (hx : Bound x l u) (hy : Bound y a b) (h : 0 ≤ l ∧ 0 < a) :
    Bound (x/y) (l/b) (u/a) :=
  ⟨div_le_div₀ (h.1.trans hx.left) hx.left (h.2.trans_le hy.left) hy.right,
    div_le_div₀ (h.1.trans (hx.left.trans hx.right)) hx.right h.2 hy.left⟩
theorem sq (hx : Bound x l u) (h : 0 ≤ l) : Bound (x^2) (l^2) (u^2) := by
  simp only [pow_two]
  exact hx.mul hx ⟨h,h⟩

theorem squareStep {k : ℕ} (hx : Bound (z k) l u)
    (h : 0 ≤ l ∧ a ≤ l*l ∧ u*u ≤ b) : Bound (z (k+k)) a b := by
  rw [z_add]
  exact (hx.mul hx ⟨h.1,h.1⟩).mono h.2

theorem oddStep {k : ℕ} (hx : Bound (z k) l u)
    (h : 0 ≤ l ∧ a ≤ l*l*(1-Cfg.h) ∧ u*u*(1-Cfg.h) ≤ b) :
    Bound (z (k+k+1)) a b := by
  rw [z_succ,z_add]
  exact ((hx.mul hx ⟨h.1,h.1⟩).mul (.exact _)
    ⟨mul_nonneg h.1 h.1,(sub_pos.mpr Cfg.h_small).le⟩).mono h.2

end Bound
end R65.Clock
