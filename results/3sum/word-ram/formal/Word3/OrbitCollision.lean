import Word3.OrbitTypical

/-!
Counting distinct images from the second moment restricted on its first
argument. All probabilities refer to uniform finite samples.
-/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped BigOperators Classical

variable {X Y : Type*} [Fintype X]

def collisions (p : X → Prop) (f : X → Y) : ℝ :=
  𝔼 x, 𝔼 y, flag (p x) * flag (f y = f x)

theorem collisions_nonneg (p : X → Prop) (f : X → Y) : 0 ≤ collisions p f :=
  avg_nonneg fun _ => avg_nonneg fun _ => mul_nonneg (flag_nonneg _) (flag_nonneg _)

theorem sum_select {V : Finset Y} (u : Y → ℝ) {x : Y} (hx : x ∈ V) :
    ∑ y ∈ V, u y * flag (x=y) = u x := by
  rw [sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · exact fun h => False.elim (h hx)

theorem sq_mass [DecidableEq Y] (p : X → Prop) (f : X → Y) :
    (𝔼 x, flag (p x))^2 ≤ ((univ.image f).card : ℝ) * collisions p f := by
  let V := univ.image f
  let n (a : Y) := 𝔼 x, flag (p x) * flag (f x = a)
  have hv (x : X) : f x ∈ V := mem_image_of_mem _ (mem_univ x)
  have hmass : (𝔼 x, flag (p x)) = ∑ a ∈ V, n a := by
    unfold n
    rw [← expect_sum_comm]
    exact avg_congr fun x => (sum_select (fun _ => flag (p x)) (hv x)).symm
  have h2 : (∑ a ∈ V, (n a)^2) ≤ collisions p f := by
    calc
      _ ≤ ∑ a ∈ V, n a * (𝔼 v, flag (f v = a)) := by
        apply sum_le_sum
        intro a _
        rw [pow_two]
        apply mul_le_mul_of_nonneg_left _ (avg_nonneg fun _ =>
          mul_nonneg (flag_nonneg _) (flag_nonneg _))
        apply avg_mono
        intro x
        by_cases h : p x
        · simp [h]
        · simpa [h] using flag_nonneg (f x = a)
      _ = 𝔼 v, n (f v) := by
        simp only [mul_expect]
        rw [← expect_sum_comm]
        exact avg_congr fun v => sum_select n (hv v)
      _ = collisions p f := by
        unfold n collisions
        rw [expect_comm]
        exact avg_congr fun v => avg_congr fun x => by rw [show (f v = f x) = (f x = f v) from propext eq_comm]
  have hh := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℝ)) n
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  rw [hmass]
  exact hh.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

theorem many_values [DecidableEq Y] {p : X → Prop} {f : X → Y} {b : ℕ}
    (h : 1/2 ≤ 𝔼 x, flag (p x))
    (hc : (2:ℝ)^b * collisions p f ≤ 200) :
    (2:ℝ)^b / 800 ≤ ((univ.image f).card:ℝ) := by
  have h1 := (pow_le_pow_left₀ (by norm_num) h 2).trans (sq_mass p f)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2:ℝ)^b by positivity)
  have h3 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) (univ.image f).card)
  linarith only [h2,h3]

end Word3.Orbit
