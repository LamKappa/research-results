import Word3.OrbitHash

/-!
Choice of a single common header matrix and two residual matrices.
No independence between the two occupancy events is assumed.
-/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped BigOperators Classical

theorem avg_rotate {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] (f : X → Y → Z → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 z, f x y z) = 𝔼 z, 𝔼 x, 𝔼 y, f x y z := by
  rw [avg_congr (fun x => expect_comm univ univ (f x)),expect_comm]

variable {G H A B : Type*} [Fintype G] [DecidableEq G] (p : ℕ) [Fact p.Prime]
variable [AddCommGroup H] [AddCommGroup A] [AddCommGroup B]
variable [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) B]
variable [Fintype H] [Fintype A] [Fintype B] {k : ℕ}

private theorem three_terms (hp : 4 < p) {src : Bool} (s : Layout G k)
    (hH : 2^(242560*k) ≤ Fintype.card H)
    (hA : 2^sideBits src k ≤ 2^(242560*k) * Fintype.card A)
    (w : Word G) (hw : typical src s w) :
    (𝔼 P : G → H, 𝔼 R : G × Slot → A, 𝔼 v : Word G,
        flag (encode p P R src s v = encode p P R src s w)) ≤ 3/2^sideBits src k := by
  have h1 : (2:ℝ)^sideBits src k ≤ 2^(242560*k) * Fintype.card A := by exact_mod_cast hA
  have h2 : (2:ℝ)^sideBits src k ≤ (Fintype.card H:ℝ) * Fintype.card A :=
    h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hH) (Nat.cast_nonneg _))
  have hr : (0:ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg_rotate]
  refine (avg_mono (fun v => hash_collision (H:=H) (A:=A) p hp
    (side src s v) (side src s w))).trans ?_
  rw [expect_add_distrib,expect_add_distrib,←expect_div,Fintype.expect_const,same_side]
  have h3 := div_le_div_of_nonneg_right (same_weight src s w hw) hr.le
  rw [div_div] at h3
  have hl := one_div_le_one_div_of_le (by positivity) h1
  have hm := one_div_le_one_div_of_le (by positivity) h2
  refine (add_le_add (add_le_add le_rfl (h3.trans hl)) hm).trans_eq ?_
  ring

def loss (P : G → H) (R : G × Slot → A) (src : Bool) (s : Layout G k) :=
  (2:ℝ)^sideBits src k * collisions (typical src s) (encode p P R src s)

omit [Fintype H] [Fintype A] in
theorem loss_nonneg (P : G → H) (R : G × Slot → A) (src : Bool) (s : Layout G k) :
    0 ≤ loss p P R src s :=
  mul_nonneg (by positivity) (collisions_nonneg _ _)

theorem avg_loss (hp : 4 < p) {src : Bool} (s : Layout G k)
    (hH : 2^(242560*k) ≤ Fintype.card H)
    (hA : 2^sideBits src k ≤ 2^(242560*k) * Fintype.card A) :
    (𝔼 P : G → H, 𝔼 R : G × Slot → A, loss p P R src s) ≤ 3 := by
  unfold loss collisions
  simp only [← mul_expect]
  rw [avg_rotate]
  apply (le_div_iff₀' (by positivity)).mp
  apply avg_bound
  intro w
  by_cases hw : typical src s w
  · simp only [flag_yes hw,one_mul]
    exact three_terms p hp s hH hA w hw
  · simp only [flag_no hw,zero_mul,expect_const_zero]
    positivity

theorem choose_maps (hp : 4 < p) (D : Design G k)
    (hH : 2^(242560*k) ≤ Fintype.card H)
    (hA : 2^sideBits false k ≤ 2^(242560*k) * Fintype.card A)
    (hB : 2^sideBits true k ≤ 2^(242560*k) * Fintype.card B) :
    ∃ (P : G → H) (R : G × Slot → A) (U : G × Slot → B),
      (𝔼 t : Tag k, (loss p P R false (D.2 t) + loss p P U true (D.2 t))) ≤ 6 := by
  let row (P : G → H) (R : G × Slot → A) := 𝔼 t : Tag k, loss p P R false (D.2 t)
  let col (P : G → H) (U : G × Slot → B) := 𝔼 t : Tag k, loss p P U true (D.2 t)
  have h1 : (𝔼 P, 𝔼 R, row P R) ≤ 3 := by
    unfold row
    rw [avg_rotate]
    exact avg_bound fun t => avg_loss p hp (D.2 t) hH hA
  have h2 : (𝔼 P, 𝔼 U, col P U) ≤ 3 := by
    unfold col
    rw [avg_rotate]
    exact avg_bound fun t => avg_loss p hp (D.2 t) hH hB
  have he : (𝔼 P, ((𝔼 R, row P R) + (𝔼 U, col P U))) ≤ 6 := by
    rw [expect_add_distrib]
    exact (add_le_add h1 h2).trans_eq (by norm_num : (3:ℝ) + 3 = 6)
  obtain ⟨P,_,hP⟩ := exists_le_of_expect_le univ_nonempty he
  obtain ⟨R,_,hR⟩ := exists_le_of_expect_le univ_nonempty (le_refl (𝔼 R, row P R))
  obtain ⟨U,_,hU⟩ := exists_le_of_expect_le univ_nonempty (le_refl (𝔼 U, col P U))
  refine ⟨P,R,U,?_⟩
  rw [expect_add_distrib]
  exact (add_le_add hR hU).trans hP

theorem half_good {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ)
    (h0 : ∀ x, 0 ≤ f x) (h : (𝔼 x, f x) ≤ 6) :
    Fintype.card X ≤ 2 * (univ.filter (fun x => f x ≤ 200)).card := by
  have hh (x : X) : 200 * (1 - flag (f x ≤ 200)) ≤ f x := by
    by_cases hx : f x ≤ 200
    · simpa [hx] using h0 x
    · simpa [hx] using (not_le.mp hx).le
  have ht := (avg_mono hh).trans h
  rw [←mul_expect,expect_sub_distrib,Fintype.expect_const,avg_flag] at ht
  have he := (le_div_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α:=X)) :
    (0:ℝ) < Fintype.card X)).mp (show (1/2:ℝ) ≤ ((univ.filter (fun x => f x ≤ 200)).card:ℝ) / Fintype.card X from by linarith only [ht])
  have hc : (Fintype.card X:ℝ) ≤ 2 * ((univ.filter (fun x => f x ≤ 200)).card:ℝ) := by
    linarith only [he]
  exact_mod_cast hc

end Word3.Orbit
