import BOne.CellDrop

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! All three density comparisons use the same cell, Gaussian
coordinate, and normalization. -/
open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c α β γ l m n d f g ε C τ : ℝ}
  {u v w : Plane}
variable {G : Frame M.T (Aug E)} {N : Finset E} {e i j k : E}

structure Paid (N : Finset E) (e i j k : E) (C : ℝ) : Prop where
  hi : C*mass N e ≤ bill N e i
  hj : C*mass N e ≤ bill N e j
  hk : C*mass N e ≤ bill N e k

def normalizedSum (a b c : ℝ) (u v w : Plane) :=
  a/‖u‖⁻¹+b/‖v‖⁻¹+c/‖w‖⁻¹

omit [BorelSpace E] in
theorem Paid.cycle (h : Paid N e i j k C) : Paid N e j k i C := ⟨h.hj,h.hk,h.hi⟩

theorem normalized_total {L : ℝ} (h : L=normalizedSum a b c u v w) (hp : 0 < L) :
    portion L a ‖u‖ + portion L b ‖v‖ + portion L c ‖w‖ = 1 := by
  unfold portion
  rw [←mul_add,←mul_add,show a/‖u‖⁻¹+b/‖v‖⁻¹+c/‖w‖⁻¹=L from h.symm,inv_mul_cancel₀ hp.ne']

variable (P : Paid N e i j k C) (D : Spin u v w l m n a b c α β γ)

include D in
theorem Spin.range_sum (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a+b+c=1)
    (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) :
    normalizedSum a b c u v w ∈ Set.Ioc (0:ℝ) 1 := by
  unfold normalizedSum
  simp only [div_inv_eq_mul]
  exact ⟨by positivity,(add_le_add (add_le_add
    (mul_le_of_le_one_right ha.le (small_radius D.hu))
    (mul_le_of_le_one_right hb.le (small_radius D.hv)))
    (mul_le_of_le_one_right hc.le (small_radius D.hw))).trans_eq h⟩

include P D
theorem Paid.clear (ε : ℝ) :
    C*mass N e*Tilt.energy l m n/4 ≤ fee N e i j k a b c ε := by
  unfold Tilt.energy fee
  linarith only [absent D.hu N e i P.hi a ε,absent D.hv N e j P.hj b ε,
    absent D.hw N e k P.hk c ε]

theorem Paid.save {L : ℝ} (hL : L ∈ Set.Ioc (0:ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 ≤ ε)
    (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) :
    fee (wall N) (ground e) (stretch i l ‖u‖) (stretch j m ‖v‖) (stretch k n ‖w‖)
      (portion L a ‖u‖) (portion L b ‖v‖) (portion L c ‖w‖) ε +
      C*mass N e*Tilt.energy l m n/4 ≤ fee N e i j k a b c ε := by
  unfold Tilt.energy fee
  linarith only [present hu D.hu hL.1 hL.2 ha he N e i P.hi,
    present hv D.hv hL.1 hL.2 hb he N e j P.hj,present hw D.hw hL.1 hL.2 hc he N e k P.hk]

omit P D [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Data.remainder (d : Data G x y z u v w a b c) {L : ℝ}
    (hL : L=normalizedSum a b c u v w) (hp : 0 < L)
    (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) :
    let a' := portion L a ‖u‖
    let b' := portion L b ‖v‖
    let c' := portion L c ‖w‖
    Rig M G (M.T.scale ‖u‖⁻¹ x) (M.T.scale ‖v‖⁻¹ y) (M.T.scale ‖w‖⁻¹ z) a' b' c' ∧
    Diagram (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) (‖w‖⁻¹ • w)
      (Tilt.interior a' b' c') (Tilt.interior b' c' a') (Tilt.interior c' a' b') := by
  have d' := (d.scale (inv_pos.mpr hu) (inv_pos.mpr hv) (inv_pos.mpr hw)).mult (inv_pos.mpr hp)
  have hx := unit_remainder (M:=M) hu d.hu.symm
  have hy := unit_remainder (M:=M) hv d.hv.symm
  have hz := unit_remainder (M:=M) hw d.hw.symm
  exact ⟨⟨d'.hx,d'.hy,d'.hz,hx,hy,hz,d'.ha,d'.hb,d'.hc,normalized_total hL hp,d'.stationary⟩,
    (from_vectors d'.balance d'.ha d'.hb d'.hc (d'.hu.trans hx) (d'.hv.trans hy)
      (d'.hw.trans hz)).2⟩

end BOne.Cell
