import BOne.BendPrimitive
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Two differentiations under the angular integral. The derivative
majorant holds simultaneously in a neighborhood and for all t > 0. -/
variable {d p q k t T U a b x y ε : ℝ}
variable {F G : Fn} {u : ℝ}

def Next (F G : Fn) := ∀ d p q k u t : ℝ, 0 < p-k*u → 0 < t →
  HasDerivAt (fun x => slice F (segment d p q k x) t)
    (slice G (segment d p q k u) t) u

theorem next_term : Next initial first :=
  fun d p q k u t _ ht => term_diff d p q k t u ht
theorem next_first : Next first second :=
  fun d p q k u t hp ht => first_diff d p q k t u ht hp

theorem deriv_area (hf : Regular F) (hg : Regular G) (hd : Next F G)
    (d q : ℝ) (hp : 0 < p-k*u) (hT : Span T) :
    HasDerivAt (fun x => area F (segment d p q k x) T) (area G (segment d p q k u) T) u := by
  let A := segment d p q k
  have hv : well (A u) := hp
  have hc : Continuous A := by unfold A segment;fun_prop
  let S := {x : ℝ | well (A x) ∧ bound (A x) ≤ bound (A u)+1}
  have hs : S ∈ 𝓝 u := (hc.tendsto u).eventually (nearby hv)
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.1).mp (hf.int hv root hT)
  simp only [area,intervalIntegral.integral_of_le hT.1]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun x => slice F (A x)) (F':=fun x => slice G (A x)) (bound:=fun _ => bound (A u)+1)
    (μ:=volume.restrict (Ioc 0 T)) hs
    (Eventually.of_forall fun x => (hf.meas _).aestronglyMeasurable) h
    (hg.meas _).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro x hx
    exact (hg.est hx.1 t ⟨ht.1,ht.2.trans hT.2⟩).trans hx.2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro x hx
  exact hd d p q k x t hx.1 ht.1

theorem deriv_both (hf : Regular F) (hg : Regular G) (hd : Next F G)
    (d q : ℝ) (hp : 0 < p-k*u) (hT : Span T) (hU : Span U) :
    HasDerivAt (fun x => both F (segment d p q k x) T U)
      (both G (segment d p q k u) T U) u :=
  ((deriv_area hf hg hd d q hp hT).const_mul 2).sub (deriv_area hf hg hd d q hp hU)

end BOne.Bend
