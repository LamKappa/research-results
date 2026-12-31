import BOne.BendWeight

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! The scalar part of the strict tangential Hessian estimate.
The square slack and the strict coefficient bound are pointwise
on the whole open interval. No division by q occurs. -/
variable {d p q k t T U a b x y ε : ℝ}
variable {r m s : ℝ}

def growth (r s t : ℝ) := s*(1-r^2*t^4)/((1+t^2)*(1+r^2*t^2))
def cost (r m s t : ℝ) := s*(r^2*(m-t^2)^2/(1+r^2*t^2))
def addend (r m : ℝ) := r*(1-r*m)/(1+r)
def ratio (r t : ℝ) := r*(1+t^2)/((1+r)*(1+r*t^2))
def step (r m T : ℝ) := m*(1+r^2*m)/(T^2-m)

structure Range (r m T : ℝ) : Prop where
  hr : 0 ≤ r
  hm : 0 < m
  limit : m < T^2
  top : r*T^2 < 1

theorem Range.small (h : Range r m T) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ T) :
    r*t^2 < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hu _) h.hr) h.top

theorem Range.factor (h : Range r m T) : 0 ≤ addend r m := by
  have he := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.limit.le h.hr) h.top
  exact div_nonneg (mul_nonneg h.hr (sub_nonneg.mpr he.le)) (add_nonneg zero_le_one h.hr)

theorem Range.inc (h : Range r m T) (hs : 0 < s) (ht : 0 < t) (hu : t < T) :
    0 < growth r s t := by
  have h1 := h.small ht.le hu.le
  have h2 := mul_nonneg h.hr (sq_nonneg t)
  have h3 : r^2*t^4 < 1 := by
    have he := pow_lt_pow_left₀ h1 h2 (by decide : 2≠0)
    linarith only [he]
  unfold growth
  have := sub_pos.mpr h3
  positivity

theorem strict_ratio (hr : 0 ≤ r) (t : ℝ) : ratio r t ∈ Ico (0:ℝ) 1 := by
  unfold ratio
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  linarith only [sq_nonneg (r*t),mul_nonneg hr (sq_nonneg t)]

theorem convert_cost (hr : 0 ≤ r) (m s t : ℝ) :
    cost r m s t+addend r m*s*(m-t^2) =
      growth r s t * (1+r^2*m)*ratio r t*(m-t^2) := by
  unfold cost addend growth ratio
  field_simp
  ring

theorem Range.strict (h : Range r m T) (hs : 0 < s) (ht : 0 < t) (hu : t < T) :
    cost r m s t + addend r m*s*(m-t^2) < step r m T * growth r s t * (T-t)^2 := by
  have hg := h.inc hs ht hu
  have hp := h.hm
  have hx := sub_pos.mpr h.limit
  have hc : 0 < 1+r^2*m := by positivity
  have hw := strict_ratio h.hr t
  rw [convert_cost h.hr,step]
  have h0 : ratio r t*(m-t^2) < m/(T^2-m)*(T-t)^2 := by
    rcases le_or_gt m (t^2) with he|he
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hw.1 (sub_nonpos.mpr he))
        (mul_pos (div_pos hp hx) (pow_pos (sub_pos.mpr hu) 2))
    refine lt_of_lt_of_le (mul_lt_of_lt_one_left (sub_pos.mpr he) hw.2) ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hx]
    linarith only [sq_nonneg (m-T*t)]
  refine lt_of_lt_of_eq (b:=growth r s t*(1+r^2*m)*(m/(T^2-m)*(T-t)^2))
    ?_ (by ring)
  rw [mul_assoc _ (ratio r t)]
  exact mul_lt_mul_of_pos_left h0 (mul_pos hg hc)

theorem Range.cost (h : Range r m T) (hs : 0 < s) (ht : 0 < t) (hu : t < T)
    {s₀ : ℝ} (hcov : 0 ≤ (s-s₀)*(m-t^2)) :
    Bend.cost r m s t + addend r m*s₀*(m-t^2) < step r m T * growth r s t * (T-t)^2 := by
  linarith only [h.strict hs ht hu,mul_nonneg h.factor hcov]

end BOne.Bend
