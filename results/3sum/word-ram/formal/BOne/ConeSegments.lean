import BOne.ConeSweep

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

open Press Gain
variable {K X I : Type} [Field K] [MetricSpace X] [Fintype I] [DecidableEq I]
  (T : ConeData X) (A : Prices.Atlas K X) (x : X) (y : I → X)

theorem leg (hx : dist T.vertex x = 1) : Gain.Leg (full T A x y) := by
  refine ⟨full_mono T A x y,full_convex T A x y,?_⟩
  intro r s hr hrs
  have h := A.label_move (Rectangle.Multi.sites T.vertex (single T x y s))
    (Rectangle.Multi.sites T.vertex (single T x y r))
  simp only [Fintype.sum_option,Rectangle.Multi.sites,single,Option.elim_none,Option.elim_some,
    dist_self,sum_const_zero,add_zero,zero_add,apart T (hr.trans hrs) hr,hx,
    abs_of_nonneg (sub_nonneg.mpr hrs),mul_one] at h
  exact (le_abs_self _).trans h

omit [Fintype I] [DecidableEq I] in
theorem continuous_fee {U : Type} [TopologicalSpace U]
    {f : U → I → ℝ} {u : U} (hf : ContinuousAt f u) (hu : Press.Pos (f u)) :
    ContinuousAt (fun v => feeSites T y (f v)) u := by
  apply continuousAt_pi.mpr
  intro i
  have hp : ContinuousAt (fun v => (f v i)⁻¹) u :=
    ((continuous_apply i).continuousAt.comp hf).inv₀ (hu i).ne'
  have ht := (scale_continuous T (y i)).continuousAt
    (Ici_mem_nhds (inv_pos.mpr (hu i)))
  exact Tendsto.comp (f:=fun v => (f v i)⁻¹) ht.tendsto hp.tendsto

def sweep (a b : I → ℝ) (v : ℝ) := full T A x (feeSites T y (Filtration.blend a b v))

variable {a b : I → ℝ}
theorem segment (hx : dist T.vertex x=1) (ha : Press.Pos a) (hb : Press.Pos b) :
    Segment (sweep T A x y a b) := by
  refine ⟨fun v _ => leg T A x _ hx,?_⟩
  intro r _ v hv
  have hc : ContinuousAt (fun t => feeSites T y (Filtration.blend a b t)) v :=
    continuous_fee T y (show ContinuousAt (Filtration.blend a b) v by unfold Filtration.blend;fun_prop)
      (Filtration.blend_pos ha hb hv)
  have h : ContinuousAt (fun t => single T x (feeSites T y (Filtration.blend a b t)) r) v := by
    apply continuousAt_pi.mpr
    rintro (_ | i)
    · exact continuousAt_const
    exact (continuous_apply i).continuousAt.comp hc
  exact ((rate_continuous T A).continuousAt.comp h).continuousWithinAt

omit [Fintype I] [DecidableEq I] in
theorem compose (a b : I → ℝ) (u v w : ℝ) :
    Filtration.blend (Filtration.blend a b u) (Filtration.blend a b v) w = Filtration.blend a b (mix u v w) := by
  funext i
  unfold Filtration.blend mix
  ring

theorem covered (hx : dist T.vertex x=1)
    (ready : ∀ a b, Press.Pos a → Press.Pos b → realized (sweep T A x y a b))
    (ha : Press.Pos a) (hb : Press.Pos b) :
    Covered (sweep T A x y a b) := by
  refine ⟨segment T A x y hx ha hb,?_⟩
  intro u v hu huv hv
  have h0 : Press.Pos (Filtration.blend a b u) := Filtration.blend_pos ha hb ⟨hu,huv.le.trans hv⟩
  have h1 : Press.Pos (Filtration.blend a b v) := Filtration.blend_pos ha hb ⟨hu.trans huv.le,hv⟩
  refine ⟨_,segment T A x y hx h0 h1,ready _ _ h0 h1,?_⟩
  intro t _
  rw [sweep,sweep,compose]

end BOne.Radial
