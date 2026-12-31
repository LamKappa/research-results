import BOne.CellOrder

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Clear both sine denominators before passing to the limit.
A zero supplementary angle would force the sum of the two remaining
thresholds to vanish. -/
open Gauss Real Tilt
variable {δ ρ C ε : ℝ} {v : Profile}

def Profile.rad (v : Profile) := Gauss.radius v.a v.y v.z
def Profile.cross (v : Profile) := v.y^2 + v.z^2 + 2*cos v.a*v.y*v.z

theorem radial_formula {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) π) (x y : ℝ) :
    Gauss.radius a x y*sin a^2 = x^2+y^2+2*cos a*x*y := by
  have hs := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  rw [Gauss.radius,Gauss.cut,add_mul,div_pow,div_mul_cancel₀ _ (by positivity),sin_sq]
  ring

theorem Interior.cross_eq (h : Interior v δ ρ) : v.rad * sin v.a^2 = v.cross :=
  radial_formula ⟨h.pa,h.lt_pi⟩ _ _

theorem radius_order {z x y x' y' a b : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (he : integrand z x' y' b ≤ integrand z x y a) : Gauss.radius a x y ≤ Gauss.radius b x' y' := by
  rw [integrand,integrand,div_le_div_iff_of_pos_right (by positivity),
    kernel_eq hz (radius_nn ..),kernel_eq hz (radius_nn ..)] at he
  exact le_of_not_gt fun hh => (radial_anti hz.1 (radius_nn ..) hh).not_ge he

theorem Contact.cleared (q : Contact v δ ρ C ε) (hs : 2*ε < v.s) (ht : 2*ε < v.t) :
    v.cross*sin v.b^2 ≤ v.cycle.cross*sin v.a^2 := by
  have h : v.rad ≤ v.cycle.rad := radius_order q.inside.d (q.order hs ht)
  rw [←q.cross_eq,←q.cycle.cross_eq]
  change v.rad * sin v.a^2 * sin v.b^2 ≤ v.cycle.rad * sin v.b^2 * sin v.a^2
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (sq_nonneg _)

theorem Follows.cross {p : ℕ → Profile} (h : Follows p v) :
    Approaches (fun n => (p n).cross) v.cross :=
  ((h.y.pow 2).add (h.z.pow 2)).add
    (((((continuous_cos.tendsto _).comp h.a).const_mul 2).mul h.y).mul h.z)

variable (D : Family δ ρ C)

theorem Family.weight : 0 < D.v.r := by
  by_contra! bad
  have h := D.valid
  have ha : D.v.a=0 := le_antisymm
    (not_lt.mp fun ha => bad.not_gt (h.side.mp ha)) h.inside.a.1
  obtain ⟨_,hs,ht,hx⟩ := h.half ha
  have hb : 0 < sin D.v.b := sin_pos_of_pos_of_lt_pi
    (h.cycle.side.mpr (show 0 < D.v.s by rw [hs];norm_num)) h.cycle.lt_pi
  have h0 : Approaches (fun n => 2*D.ε n) 0 := by
    simpa only [mul_zero] using D.zero.const_mul 2
  have he := h0.eventually_lt D.limit.s (by rw [hs];norm_num)
  have hf := h0.eventually_lt D.limit.t (by rw [ht];norm_num)
  have hu := D.limit.cross.mul ((approach_sin D.limit.b).pow 2)
  have hw := D.limit.cycle.cross.mul ((approach_sin D.limit.a).pow 2)
  have hh := le_of_tendsto_of_tendsto hu hw (show ∀ᶠ n in lane,
      (D.p n).cross * sin (D.p n).b^2 ≤ (D.p n).cycle.cross * sin (D.p n).a^2 from by
    filter_upwards [he,hf] with n hn hm using (D.contact n).cleared hn hm)
  have eq : D.v.cross = (D.v.y+D.v.z)^2 := by rw [Profile.cross,ha,cos_zero];ring
  rw [eq,ha,sin_zero,zero_pow (by decide : 2≠0),mul_zero] at hh
  exact hh.not_gt (mul_pos (pow_pos hx 2) (pow_pos hb 2))

theorem Family.interior : Interior D.v δ ρ :=
  ⟨D.valid,D.valid.side.mpr D.weight,D.valid.cycle.side.mpr D.cycle.weight,
    D.valid.cycle.cycle.side.mpr D.cycle.cycle.weight⟩

theorem Family.loose : ∀ᶠ n in lane, 2*D.ε n < (D.p n).r := by
  have h : Approaches (fun n => 2*D.ε n) 0 := by simpa only [mul_zero] using D.zero.const_mul 2
  exact h.eventually_lt D.limit.r D.weight

end BOne.Cell
