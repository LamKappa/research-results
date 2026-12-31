import BOne.CircleExpansion

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real

/-! Uniform control on a compact spectator box. The small penalty
is allowed to tend to zero independently of the contact angles. -/
variable {a b x y σ ρ c : ℝ}

theorem accel_order (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ accel b x y 0 ∧ accel b x y 0 ≤ accel a x y 0 := by
  rw [accel_zero ha hx hy,accel_zero (ha.trans hab) hx hy]
  have hi := cpos ha hx hy
  have hj := cpos (ha.trans hab) hx hy
  have hn := sub_nonneg.mpr (pow_le_one₀ (ha.trans hab) hb (n:=2))
  constructor
  · positivity
  apply div_le_div₀
  · exact mul_nonneg (by linarith only [hn,pow_le_pow_left₀ ha hab 2]) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀ ha hab 2) _)
      (sq_nonneg _)
  · positivity
  gcongr
  exact chord_order hab hx.le hy.le

theorem accel_margin (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hc : 0 < c) (hx : x ∈ Icc c 1) (hy : y ∈ Icc c 1) : c^2/32 ≤ accel a x y 0 := by
  have h0 := hc.trans_le hx.1
  have h1 := hc.trans_le hy.1
  have ht := cpos ha h0 h1
  have hu : chord a x y ≤ 2 := (chord_max (by linarith) h0.le h1.le).trans
    (by linarith only [hx.2,hy.2])
  have hv : 1/2 ≤ 1-a^2 := by nlinarith
  rw [accel_zero ha h0 h1,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hu 3) (sq_nonneg c),
    mul_le_mul hv (pow_le_pow_left₀ hc.le hy.1 2) (sq_nonneg c) (show 0 ≤ 1-a^2 by linarith)]

def cap (c : ℝ) := (2+4/c)^2/c + 4/c

theorem tax_bound (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hc : 0 < c) (hx : x ∈ Icc c 1) (hy : y ∈ Icc c 1) :
    tax a x y 0 ≤ cap c := by
  have h0 := hc.trans_le hx.1
  have h1 := hc.trans_le hy.1
  have ht := cpos ha h0 h1
  have hu := span_pos a h0 h1
  have hm : x+a*y ≤ chord a x y := by
    apply (sq_le_sq₀ (by positivity) ht.le).mp
    rw [chord_sq (by linarith) h0.le h1.le]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ ha (show a ≤ 1 by linarith) (n:=2))
      (sq_nonneg y)]
  have hz : 1+speed a x y 0 ≤ 2 := by
    rw [speed_zero ha h0 h1]
    linarith only [(div_le_one ht).mpr hm]
  have hl : 0 ≤ 1+speed a x y 0 := by rw [speed_zero ha h0 h1];positivity
  have hd : span a x y ≤ 4 := by
    unfold span
    linarith only [chord_max (by linarith : a ≤ 1) h0.le h1.le,hx.2,hy.2]
  have hs : span a x y / x ≤ 4/c :=
    (div_le_div_of_nonneg_right hd h0.le).trans
      (div_le_div_of_nonneg_left (by norm_num) hc hx.1)
  have hq : |1+speed a x y 0-span a x y/x| ≤ 2+4/c :=
    abs_le.mpr ⟨by linarith only [hs,hl],by
      linarith only [hz,show 0 ≤ span a x y/x by positivity,show (0:ℝ) ≤ 4/c by positivity]⟩
  rw [tax,cap,add_zero]
  exact add_le_add (div_le_div₀ (sq_nonneg _) (sq_le_sq.mpr (hq.trans (le_abs_self _)))
      hc hx.1)
    (div_le_div₀ (by norm_num) (by nlinarith only [pow_le_pow_left₀ hl hz 2]) hc hy.1)

end BOne.Circle
