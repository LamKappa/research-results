import BOne.CellPenalty
import BOne.TiltLoss
import BOne.CellResample

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Three projected points are unit vectors even when some
residual is zero. Bound the entire loss by their squared axial motion. -/
open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c α β γ l m n d f g ε C τ : ℝ}
  {u v w : Plane}

structure Spin (u v w : Plane) (l m n a b c α β γ : ℝ) : Prop where
  hu : ‖u‖^2 = 1-l^2
  hv : ‖v‖^2 = 1-m^2
  hw : ‖w‖^2 = 1-n^2
  eq : a • u+b • v+c • w=0
  ha : α ∈ Set.Icc (0:ℝ) π
  hb : β ∈ Set.Icc (0:ℝ) π
  hc : γ ∈ Set.Icc (0:ℝ) π
  diagram : Diagram (Planar.join l u) (Planar.join m v) (Planar.join n w) α β γ

theorem Spin.cycle (D : Spin u v w l m n a b c α β γ) :
    Spin v w u m n l b c a β γ α :=
  ⟨D.hv,D.hw,D.hu,Tilt.rotate D.eq,D.hb,D.hc,D.ha,D.diagram.cycle⟩

theorem spin_exists (hu : ‖u‖^2=1-l^2) (hv : ‖v‖^2=1-m^2) (hw : ‖w‖^2=1-n^2)
    (eq : a • u+b • v+c • w=0) : ∃ α β γ, Spin u v w l m n a b c α β γ := by
  have hu' : ‖Planar.join l u‖=1 := unit_len (by rw [norm_point,hu];ring)
  have hv' : ‖Planar.join m v‖=1 := unit_len (by rw [norm_point,hv];ring)
  have hw' : ‖Planar.join n w‖=1 := unit_len (by rw [norm_point,hw];ring)
  exact ⟨_,_,_,hu,hv,hw,eq,opp_range _,opp_range _,opp_range _,hu',hv',hw',
    opp_inner hv' hw',opp_inner hw' hu',opp_inner hu' hv'⟩

variable (q : Close r s t d f g a b c ε C τ)
  (hn : drift r s t l m n ≤ 0) (hp : 0 ≤ drift a b c l m n)
  (D : Spin u v w l m n a b c α β γ)
include q hn hp D

theorem Spin.error : (2*π)⁻¹*|d-α| ≤ ε*C*Tilt.energy l m n/16 :=
  q.error hn hp (gram_difference q.tri D.eq D.hu D.hv D.hw D.diagram.ha) D.ha

theorem Spin.limit (N : Finset E) (e j k : E) :
    twoHit N e j k α - twoHit N e j k d ≤ mass N e*(ε*C*Tilt.energy l m n/16) := by
  have hs := (abs_le.mp (twoHit_bound N e j k q.tri.ha D.ha)).1
  refine le_trans (b:=mass N e*((2*π)⁻¹*|d-α|)) (by linarith only [hs]) ?_
  exact mul_le_mul_of_nonneg_left (D.error q hn hp) (flat_nonneg N e ∅)

theorem Spin.total (N : Finset E) (e i j k : E) :
    trial N e i j k α β γ - compareAt N e i j k a b c ≤
      ε*(C*mass N e*Tilt.energy l m n/4) := by
  have h1 := D.limit q hn hp N e j k
  have h2 := D.cycle.limit q.cycle (by rwa [drift_cycle]) (by rwa [drift_cycle]) N e k i
  have h3 := D.cycle.cycle.limit q.cycle.cycle (by rwa [drift_cycle,drift_cycle])
    (by rwa [drift_cycle,drift_cycle]) N e i j
  rw [energy_cycle] at h2
  rw [energy_cycle,energy_cycle] at h3
  rw [compareAt,q.tri.turn,q.tri.cycle.turn,q.tri.cycle.cycle.turn]
  unfold Cell.trial
  have hm : 0 ≤ mass N e := flat_nonneg N e ∅
  have h4 := mul_nonneg (mul_nonneg (mul_nonneg q.he.le q.hc.le) hm) (energy_nn l m n)
  linarith only [h1,h2,h3,h4]

end BOne.Cell
