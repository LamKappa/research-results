import BOne.CircleTouch

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Radial Word3
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X}
  {a b c m r s t : ℝ} {σ ρ d : ℝ}
variable {M : Model K X} {A : Prices.Atlas K X}

/-! A supporting inequality with the spectator angle fixed. Distances
are resolved into their tangential and normal components. -/
theorem leg_identity (h : Legal m a b c) (s t : ℝ) :
    s^2+t^2+2*cos a*s*t = (s*sin b+t*sin c)^2+(s*cos b-t*cos c)^2 := by
  rw [h.cosine]
  linear_combination -s^2*sin_sq_add_cos_sq b - t^2*sin_sq_add_cos_sq c

theorem endpoint (h : Legal m a b c) (s t : ℝ) :
    s*sin b+t*sin c ≤ chord (cos a) s t := by
  rw [chord,leg_identity h]
  exact (le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))))

theorem tangential (hm : 0 < m) (h : Legal m a b c) (hs : 0 < s) (ht : 0 < t)
    (he : s*cos b=t*cos c) :
    chord (cos a) s t = s*sin b+t*sin c := by
  have hb := hm.trans_le h.y.margin
  have hc := hm.trans_le h.z.margin
  rw [chord,leg_identity h,he,sub_self,zero_pow (by decide : 2≠0),add_zero,
    Real.sqrt_sq (by positivity)]

theorem tangent_support (hm : 0 < m) (h : Legal m a b c) (r : ℝ)
    (hs : 0 < s) (ht : 0 < t) (he : s*cos b=t*cos c) :
    r*sin a+chord (cos a) s t ≤ P a b c r s t := by
  unfold P
  rw [tangential hm h hs ht he]
  linarith only [endpoint h.cycle t r,endpoint h.cycle.cycle r s]

namespace Peak
variable [CompleteSpace X] {f : Fan M.T}
  (q : Peak f M.A m ρ σ a b c r s t) (boundary : Boundary K) (hp : Geom.AdmitsPrices K)
include q boundary hp

theorem exact_P : P a b c r s t = r*sin a + s*sin b + t*sin c := by
  obtain ⟨hr,hs,ht⟩ := q.heights M.cat hp
  obtain ⟨h1,h2⟩ := q.common boundary hp
  rw [P,tangential q.small q.legal hs ht (h1.symm.trans h2),
    tangential q.small q.legal.cycle ht hr h2.symm,
    tangential q.small q.legal.cycle.cycle hr hs h1]
  ring

theorem exact_support : P a b c r s t = r*sin a + chord (cos a) s t := by
  obtain ⟨_,hs,ht⟩ := q.heights M.cat hp
  obtain ⟨h1,h2⟩ := q.common boundary hp
  rw [q.exact_P boundary hp,tangential q.small q.legal hs ht (h1.symm.trans h2)]
  ring

theorem away : (1-σ)/2 ≤ sin a := by
  obtain ⟨hr,hs,ht⟩ := q.heights M.cat hp
  have edge := f.edge_le M.cat M.A q.small q.legal q.good r hs.le ht.le
  have h0 := q.tight
  unfold code at h0
  have hu : (1-σ)*(r+s+t - P a b c r s t) ≤ P a b c r s t - f.charge M.A r s t := by
    linarith only [h0,q.δ,mul_nonneg (sub_nonneg.mpr q.hi)
      (q.δ.trans_le q.gap).le]
  have hl : r*(1-sin a) ≤ r+s+t-P a b c r s t := by
    rw [q.exact_support boundary hp]
    linarith only [chord_max (cos_le_one a) hs.le ht.le]
  have hi : P a b c r s t - f.charge M.A r s t ≤ r*sin a := by
    rw [q.exact_support boundary hp]
    linarith only [edge]
  have hh := (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr q.hi)).trans (hu.trans hi)
  apply le_of_mul_le_mul_left _ hr
  linarith only [hh,mul_nonneg (mul_nonneg q.lo.le hr.le)
    (q.small.le.trans q.legal.x.margin)]

theorem sorted (hrs : s ≤ r) : cos a ≤ cos b := by
  apply le_of_mul_le_mul_left _ (q.heights M.cat hp).1
  rw [(q.common boundary hp).1]
  exact mul_le_mul_of_nonneg_right hrs q.legal.y.nonneg

theorem cutoff (hrs : s ≤ r) : (1-σ)/4 ≤ cos b := by
  have hl := q.rotate.rotate.away boundary hp
  have he : sin c = sin a*cos b + cos a*sin b := q.legal.cycle.cycle.sine
  linarith only [hl,he,q.sorted boundary hp hrs,
    mul_le_of_le_one_left q.legal.y.nonneg (sin_le_one a),
    mul_le_of_le_one_right q.legal.x.nonneg (sin_le_one b)]

theorem pivot_cos (hrs : s ≤ r) (hrt : t ≤ r) : cos a ≤ 1/2 := by
  have h1 := q.sorted boundary hp hrs
  have h2 := q.rev.sorted boundary hp hrt
  have h0 := q.legal.x.nonneg
  have ht := q.legal.gram
  have hu : cos a * cos a ≤ cos b * cos c :=
    mul_le_mul h1 h2 h0 q.legal.y.nonneg
  by_contra! hh
  have h3 := pow_le_pow_left₀ h0 h1 2
  have h4 := pow_le_pow_left₀ h0 h2 2
  nlinarith only [ht,hu,h3,h4,hh,mul_lt_mul_of_pos_right hh
    ((mul_pos (lt_trans (by norm_num) hh) (lt_trans (by norm_num) hh)).trans_le hu)]
end Peak

end BOne.Circle
