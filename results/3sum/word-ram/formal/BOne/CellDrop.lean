import BOne.CellSpin
import BOne.CellObjective

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Quantitative decrease of the density penalty. The same
inequality absorbs the case of an absent residual at zero fee. -/
open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c α β γ l m n d f g ε C τ : ℝ}
  {u v w : Plane}

def portion (L a R : ℝ) := L⁻¹ * (a/R⁻¹)
def stretch (i : E) (l R : ℝ) := R⁻¹ • Gauss.extend i l

theorem small_radius {R l : ℝ} (h : R^2=1-l^2) : R ≤ 1 := by nlinarith [sq_nonneg l]

theorem rate_drop {R L : ℝ} (hR : 0 < R) (h : R^2=1-l^2)
    (_hL : 0 < L) (hL1 : L ≤ 1) (ha : 0 < a) (he : 0 ≤ ε) :
    rate ε (portion L a R)*R + l^2/4 ≤ rate ε a := by
  have hr := small_radius h
  have ht : ε/(portion L a R)*R ≤ ε/a := by
    rw [portion]
    field_simp
    nlinarith
  rw [rate,max_mul_of_nonneg _ _ hR.le,one_mul]
  rcases le_total R ((1/2+ε/portion L a R)*R) with h'|h'
  · rw [max_eq_right h']
    have h1 : 1/2+ε/a ≤ rate ε a := le_max_right ..
    linarith only [ht,h1,h,sq_nonneg (R-1)]
  rw [max_eq_left h']
  linarith only [rate_one ε a,h,hr,sq_nonneg (R-1)]

theorem absent {R : ℝ} (h : R^2=1-l^2)
    (N : Finset E) (e i : E) (hb : C*mass N e ≤ bill N e i) (a ε : ℝ) :
    C*mass N e*l^2/4 ≤ rate ε a * bill N e i := by
  calc
    _ ≤ bill N e i*l^2/4 := by gcongr
    _ ≤ bill N e i := by
      linarith only [mul_le_of_le_one_right (bill_bounds N e i).1
        (show l^2 ≤ 1 by linarith only [sq_nonneg R,h]),(bill_bounds N e i).1]
    _ ≤ _ := le_mul_of_one_le_left (bill_bounds ..).1 (rate_one ..)

theorem present {R L : ℝ} (hR : 0 < R) (h : R^2=1-l^2) (hL : 0 < L) (hL1 : L ≤ 1)
    (ha : 0 < a) (he : 0 ≤ ε) (N : Finset E) (e i : E) (hb : C*mass N e ≤ bill N e i) :
    rate ε (portion L a R) * bill (wall N) (ground e) (stretch i l R) + C*mass N e*l^2/4 ≤
      rate ε a * bill N e i := by
  have hh : bill (wall N) (ground e) (stretch i l R) = R*bill N e i :=
    ret_bill N e hR h i
  rw [hh]
  have h1 := mul_le_mul_of_nonneg_right (rate_drop hR h hL hL1 ha he) (bill_bounds N e i).1
  linarith only [h1,mul_le_mul_of_nonneg_right hb (sq_nonneg l)]

theorem unit_remainder {R : ℝ} (hR : 0 < R) (hx : M.T.normSq x=R^2) :
    M.T.normSq (M.T.scale R⁻¹ x)=1 := by
  rw [ConeData.normSq_scale _ (by positivity),hx,←mul_pow,inv_mul_cancel₀ hR.ne',one_pow]

end BOne.Cell
