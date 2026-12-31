import BOne.CellBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Arc
open Filter Set Real Gauss

/-! Pair of chords on the same circle. We use the supplementary
angle, and the radial argument is the squared radius. -/
variable {d x y z a b c t R : ℝ}

def gap (b c : ℝ) := π-(b+c)

theorem cos_gap (b c : ℝ) : cos (gap b c) = sin b*sin c-cos b*cos c := by
  rw [gap,cos_pi_sub,cos_add]
  ring

theorem inside {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (h : b+c < π) :
    gap b c ∈ Ioo (0:ℝ) π := ⟨sub_pos.mpr h,sub_lt_self _ (add_pos hb hc)⟩

theorem positive_sum {b c : ℝ} (hb : b ∈ Ioo (0:ℝ) π) (hc : c ∈ Ioo (0:ℝ) π)
    (hx : x=R*cos b) (hy : y=R*cos c) (hr : 0 < R) (h : b+c < π) : 0 < x+y := by
  have he := cos_lt_cos_of_nonneg_of_le_pi hb.1.le (show π-c ≤ π by linarith only [hc.1])
    (show b < π-c by linarith only [h])
  rw [cos_pi_sub] at he
  rw [hx,hy,←mul_add]
  exact mul_pos hr (by linarith)

theorem chord_cross (b c : ℝ) :
    cos (gap b c)+cos (b-c) = 2*sin b*sin c := by
  rw [cos_gap,cos_sub]
  ring

theorem cross_pos (hb : b ∈ Ioo (0:ℝ) π) (hc : c ∈ Ioo (0:ℝ) π) :
    0 < cos (gap b c)+cos (b-c) := by
  rw [chord_cross]
  exact mul_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi hb.1 hb.2))
    (sin_pos_of_pos_of_lt_pi hc.1 hc.2)

theorem factor (hx : x=R*cos b) (hy : y=R*cos c) (ha : a ∈ Ioo (0:ℝ) π) :
    (radius a x y-R^2)*sin a^2 =
      R^2*(cos a-cos (gap b c))*(cos a+cos (b-c)) := by
  rw [sub_mul,Cell.radial_formula ha,hx,hy,cos_gap,cos_sub,sin_sq (x:=a)]
  linear_combination R^2*sin c^2*sin_sq_add_cos_sq b + R^2*(1-cos b^2)*sin_sq_add_cos_sq c

theorem common (hx : x=R*cos b) (hy : y=R*cos c) (ha : gap b c ∈ Ioo (0:ℝ) π) :
    radius (gap b c) x y=R^2 := by
  have h := factor hx hy ha
  rw [sub_self,mul_zero,zero_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (pow_ne_zero _ (sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'))

theorem kernel_antitone {s t : ℝ} (hd : d ∈ Icc (0:ℝ) 1) (hs : 0 ≤ s) (h : s ≤ t) :
    kernel d t ≤ kernel d s := by
  rcases h.eq_or_lt with rfl|h'
  · exact le_rfl
  rw [kernel_eq hd hs,kernel_eq hd (hs.trans h)]
  exact (radial_anti hd.1 hs h').le

def edge (d R : ℝ) := kernel d (R^2)/(2*π)

theorem right (hd : d ∈ Icc (0:ℝ) 1) (hx : x=R*cos b) (hy : y=R*cos c)
    (hg : 0 < gap b c) (ht : t < π) (hw : 0 ≤ cos t+cos (b-c)) (ha : a ∈ Ioo (gap b c) t) :
    edge d R ≤ integrand d x y a := by
  have hm := sin_pos_of_pos_of_lt_pi (hg.trans ha.1) (ha.2.trans ht)
  have h1 := cos_lt_cos_of_nonneg_of_le_pi hg.le (ha.2.trans ht).le ha.1
  have h2 := cos_lt_cos_of_nonneg_of_le_pi (hg.trans ha.1).le ht.le ha.2
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply kernel_antitone hd (radius_nn ..)
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_left _ (pow_pos hm 2)
  rw [factor hx hy ⟨hg.trans ha.1,ha.2.trans ht⟩]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h1.le)) (by linarith)

theorem left (hd : d ∈ Icc (0:ℝ) 1) (hx : x=R*cos b) (hy : y=R*cos c)
    (hg : gap b c < π) (ht : 0 < t) (hw : 0 ≤ cos (gap b c)+cos (b-c))
    (ha : a ∈ Ioo t (gap b c)) : integrand d x y a ≤ edge d R := by
  have hm := sin_pos_of_pos_of_lt_pi (ht.trans ha.1) (ha.2.trans hg)
  have h1 := cos_lt_cos_of_nonneg_of_le_pi (ht.trans ha.1).le hg.le ha.2
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply kernel_antitone hd (sq_nonneg _)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (pow_pos hm 2)
  rw [factor hx hy ⟨ht.trans ha.1,ha.2.trans hg⟩]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h1.le)) (by linarith)

end BOne.Arc
