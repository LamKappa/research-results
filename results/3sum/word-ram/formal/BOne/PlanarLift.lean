import BOne.PlanarMove
import BOne.LineReduce

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 860000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Planar
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Line Filter WithLp

open Finset
variable {K : Type} [Field K]

theorem bound_subset {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Finset E} (x y z : E) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    (dist x y+dist y z+dist z x)/2 ≤ Width.price S := by
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [←Width.three,mul_comm (Width.price S)]
  exact mul_le_mul_of_nonneg_left (Width.mono (insert_nonempty ..)
    (by simp [insert_subset_iff,hx,hy,hz])) (by norm_num)

theorem trace_bound (x y z : Space) :
    (dist x y+dist y z+dist z x)/2 ≤ Width.price (trace x y z) :=
  bound_subset x y z (by simp [trace]) (by simp [trace]) (by simp [trace])

theorem neg_pole : -pole = join (-1:ℝ) 0 := by
  apply ofLp_injective 2
  simp [pole,join]

theorem Shadow.lifted (H : Shadow K) : Lifted K := by
  intro X _ _ M E f a b c ha hb hc stat r s t hr hs ht
  obtain ⟨u,v,w,hu,hv,hw,hbal⟩ := balance ha hb hc stat
  have side := compare_side M E f H hr hs ht ha hb hc hu hv hw stat hbal
  have plus := side E (e:=1) (by norm_num) (fun d => by rw [one_mul])
  have minus := side E.rev (e:= -1) (by norm_num) (fun d => by rw [neg_one_mul,E.rev_vec])
  rw [←neg_pole] at minus
  have hi := Line.bill E M.A pole_unit (actual_zero M f r s t) (chart_zero M E f r s t u v w)
    M.hom M.disc plus minus
  rw [E.rest_sq,f.hx] at hu
  rw [E.rest_sq,f.hy] at hv
  rw [E.rest_sq,f.hz] at hw
  rw [triangle hbal ha hb hc hu hv hw]
  exact (trace_bound _ _ _).trans hi

theorem Shadow.boundary [Infinite K] (H : Shadow K) (hp : Geom.AdmitsPrices K) :
    BOne.Circle.Boundary K :=
  Lifted.boundary (Shadow.lifted H) hp

end BOne.Planar
