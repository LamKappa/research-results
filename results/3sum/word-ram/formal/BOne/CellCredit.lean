import BOne.CellRebate

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c α β γ l m n d f g ε C τ : ℝ}
  {u v w : Plane}
variable {G : Frame M.T (Aug E)} {N : Finset E} {e i j k : E}

theorem Data.vanish (d : Data H x y z u v w a b c)
    (fl : Flat K) (N : Finset E) (e i j k : E) (h : ¬(0 < ‖u‖ ∧ 0 < ‖v‖ ∧ 0 < ‖w‖)) :
    realThree M.cat M.A H N e x y z i j k = flatThree N e u v w i j k := by
  rcases (norm_nonneg u).eq_or_lt with h1|h1
  · exact d.zero M.cat fl M.disc M.hom _ _ _ _ _ (by rw [←d.hu,←h1];norm_num)
  rcases (norm_nonneg v).eq_or_lt with h2|h2
  · have hv := d.cycle.zero M.cat fl M.disc M.hom N e j k i (by rw [←d.hv,←h2];norm_num)
    rwa [real_cycle,flat_cycle] at hv
  have h3 : ‖w‖=0 := le_antisymm (not_lt.mp (fun h3 => h ⟨h1,h2,h3⟩)) (norm_nonneg _)
  have hw := d.cycle.cycle.zero M.cat fl M.disc M.hom N e k i j (by rw [←d.hw,h3];norm_num)
  rwa [real_cycle,real_cycle,flat_cycle,flat_cycle] at hw

variable (P : Paid N e i j k C) (D : Spin u v w l m n a b c α β γ)
  (Y : Data G x y z u v w a b c) (fl : Flat K) (he : ‖e‖=1)
  (hn : 0 ≤ ε) (hs : a+b+c=1)
include D Y fl he hn hs P

theorem Paid.rescale [CompleteSpace X] (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) :
    realThree M.cat M.A G (wall N) (ground e) x y z (Gauss.extend i l) (Gauss.extend j m)
      (Gauss.extend k n) - trial N e i j k α β γ - ε * fee N e i j k a b c ε +
        ε*(C*mass N e*Tilt.energy l m n/4) ≤ peak K ε * mass N e := by
  let L := normalizedSum a b c u v w
  have hL := D.range_sum Y.ha Y.hb Y.hc hs hu hv hw
  obtain ⟨Q,B⟩ := Y.remainder (L:=L) rfl hL.1 hu hv hw
  have h := Cell.upper fl hn (wall N) (ground e) ((ground_norm e).trans he)
    (stretch i l ‖u‖) (stretch j m ‖v‖) (stretch k n ‖w‖) Q
  have ha := trial_unwind N e i j k D.diagram B hu hv hw
  have hv' := P.save D hL Y.ha Y.hb Y.hc hn hu hv hw
  have hm : mass (wall N) (ground e) = mass N e := by rw [mass_eval,mass_eval,same_mass]
  rw [net,deficit,compareAt,hm] at h
  unfold stretch at h hv'
  rw [ha,real_scale _ M.disc _ _ _ _ _ _ _ _ _ (inv_pos.mpr hu) (inv_pos.mpr hv)
    (inv_pos.mpr hw)] at h
  unfold L at h
  linarith only [h,mul_le_mul_of_nonneg_left hv' hn]

theorem Paid.credit [CompleteSpace X] (hp : 0 ≤ peak K ε) :
    realThree M.cat M.A G (wall N) (ground e) x y z (Gauss.extend i l) (Gauss.extend j m)
      (Gauss.extend k n) - trial N e i j k α β γ - ε * fee N e i j k a b c ε +
        ε*(C*mass N e*Tilt.energy l m n/4) ≤ peak K ε * mass N e := by
  by_cases h : 0 < ‖u‖ ∧ 0 < ‖v‖ ∧ 0 < ‖w‖
  · exact P.rescale D Y fl he hn hs h.1 h.2.1 h.2.2
  rw [Y.vanish fl _ _ _ _ _ h]
  have ht := flat_unwind N e i j k D.diagram
  have hm : 0 ≤ mass N e := flat_nonneg _ _ _
  linarith only [ht,mul_le_mul_of_nonneg_left (P.clear D ε) hn,mul_nonneg hp hm]

end BOne.Cell
