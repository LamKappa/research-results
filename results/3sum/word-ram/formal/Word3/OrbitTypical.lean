import Word3.OrbitClip

/-! The clipped weight vectors admit a large set of low-multiplicity
words. An elementary variance calculation suffices for either side. -/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped BigOperators

private theorem bits_single (src : Bool) (a : Mask) (w : Nibble) :
    (𝔼 v : Nibble, flag (clip src a v = clip src a w)) = 1 / 2^width src a := by
  rw [avg_flag,nibble_card,div_eq_div_iff (by norm_num) (by positivity),one_mul]
  exact_mod_cast same_bits_count src a w

private theorem weight_single (src : Bool) (a : Mask) (w : Nibble) :
    (𝔼 v : Nibble, flag (singleWeight src a v = singleWeight src a w)) =
      mult src a w / 2^width src a := by
  rw [avg_flag,nibble_card,div_eq_div_iff (by norm_num) (by positivity),mul_comm (mult src a w:ℝ) _]
  exact_mod_cast same_weight_count src a w

private def deviation (src : Bool) (a : Mask) (v : Nibble) : ℝ :=
  (score src a v:ℝ) - meanScore src a

private theorem deviation_mean (src : Bool) (a : Mask) :
    (𝔼 v : Nibble, deviation src a v) = 0 := by
  unfold deviation
  rw [expect_sub_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card,
    ←Nat.cast_sum,nibble_card,score_average]
  push_cast
  ring

private theorem deviation_sq (src : Bool) (a : Mask) :
    (𝔼 v : Nibble, (deviation src a v)^2) ≤ 1268^2 := by
  apply avg_bound
  intro v
  have h1 : (score src a v:ℝ) ≤ 1268 := by exact_mod_cast (score_range src a v).1
  have h2 : (meanScore src a:ℝ) ≤ 1268 := by exact_mod_cast (score_range src a v).2
  unfold deviation
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1268), abs_le]
  constructor <;> linarith only [h1,h2,Nat.cast_nonneg (α:=ℝ) (score src a v),
    Nat.cast_nonneg (α:=ℝ) (meanScore src a)]

variable {G : Type*} [Fintype G] [DecidableEq G] {k : ℕ}

theorem same_side (src : Bool) (s : Layout G k) (w : Word G) :
    (𝔼 v : Word G, flag (side src s v = side src s w)) = 1 / 2^sideBits src k := by
  have h (v : Word G) : flag (side src s v = side src s w) =
      ∏ g, flag (clip src (s.val g) (v g) = clip src (s.val g) (w g)) := by
    rw [funext_iff]
    exact flag_all _
  rw [avg_congr h,avg_prod (fun g v => flag (clip src (s.val g) v = clip src (s.val g) (w g)))]
  simp only [bits_single,prod_div_distrib,prod_const_one,prod_pow_eq_pow_sum,side_width]

omit [DecidableEq G] in
private theorem typical_multiplicity (src : Bool) (s : Layout G k) (w : Word G)
    (h : typical src s w) :
    (∏ g, (mult src (s.val g) (w g):ℝ)) * 2^(242560*k) ≤ 2^sideBits src k := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 800 ≠ 0)).mp
  rw [mul_pow,←prod_pow,←pow_mul,←pow_mul]
  calc
    _ ≤ (∏ g, (2:ℝ)^score src (s.val g) (w g)) * 2^(242560*k*800) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro g _
      exact_mod_cast score_bound src (s.val g) (w g)
    _ ≤ _ := by
      rw [prod_pow_eq_pow_sum,←pow_add,Nat.mul_comm (242560*k) 800,Nat.mul_comm (sideBits src k) 800]
      exact pow_le_pow_right₀ (by norm_num) h

theorem same_weight (src : Bool) (s : Layout G k) (w : Word G) (h : typical src s w) :
    (𝔼 v : Word G, flag (groupWt (side src s v) = groupWt (side src s w))) ≤ 1/2^(242560*k) := by
  have he (v : Word G) : flag (groupWt (side src s v) = groupWt (side src s w)) =
      ∏ g, flag (singleWeight src (s.val g) (v g) = singleWeight src (s.val g) (w g)) := by
    rw [funext_iff]
    exact flag_all _
  rw [avg_congr he,avg_prod (fun g v =>
    flag (singleWeight src (s.val g) v = singleWeight src (s.val g) (w g)))]
  simp only [weight_single,prod_div_distrib,prod_pow_eq_pow_sum,side_width]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact typical_multiplicity src s w h

theorem many_typical (src : Bool) (s : Layout G k)
    (hk : 512 ≤ k) (hN : Fintype.card G = 192632*k) :
    1/2 ≤ 𝔼 w : Word G, flag (typical src s w) := by
  let f (g : G) := deviation src (s.val g)
  let L := (40000:ℝ)*k
  have hl : 0 < L := by unfold L; exact mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  have hb (w : Word G) :
      L^2 * flag (¬ typical src s w) ≤ (∑ g, f g (w g)) ^ 2 := by
    by_cases ht : typical src s w
    · rw [flag_no (not_not.mpr ht),mul_zero]
      exact sq_nonneg _
    · rw [flag_yes ht,mul_one]
      apply pow_le_pow_left₀ hl.le
      unfold f deviation
      rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum,le_sub_iff_add_le]
      have hm := score_margin src s
      unfold typical at ht
      unfold L
      exact_mod_cast (show 40000*k + (∑ g, meanScore src (s.val g)) ≤
        (∑ g, score src (s.val g) (w g)) by omega)
  have ht := avg_mono hb
  rw [←mul_expect,variance_sum f (fun g => deviation_mean _ _)] at ht
  have hu : (∑ g, 𝔼 a, (f g a)^2) ≤ L^2 * (1/2) := by
    refine (sum_le_sum (fun g _ => deviation_sq src (s.val g))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,hN]
    unfold L
    push_cast
    have hk' : (512:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α:=ℝ) k),
      Nat.cast_nonneg (α:=ℝ) k]
  have hh := (mul_le_mul_iff_right₀ (sq_pos_of_pos hl)).mp (ht.trans hu)
  simp only [flag_not,expect_sub_distrib,Fintype.expect_const] at hh
  linarith only [hh]

end Word3.Orbit
