import BOne.CellSeries
import BOne.CellFreedom

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! A simultaneous comparison at two placements in the same
sample. The two trial angles are free to move independently. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] (p : Sample K) {δ ε η : ℝ} {ρ C : ℝ}

def Sample.test (w : p.E) (u v a b c r s t ε : ℝ) :=
  (p.actualPair w u v -
    trial p.N p.e p.i (Gauss.push w p.j u) (Gauss.push w p.k v) a b c -
    ε*fee p.N p.e p.i (Gauss.push w p.j u) (Gauss.push w p.k v) r s t ε) / p.size

def Sample.center (w : p.E) (ε : ℝ) :=
  p.test w 0 0 (Tilt.interior p.r p.s p.t) (Tilt.interior p.s p.t p.r)
    (Tilt.interior p.t p.r p.s) p.r p.s p.t ε

theorem Sample.center_eq (w : p.E) (ε : ℝ) :
    p.center w ε = p.gain w 0 0/p.size + p.amount ε := by
  simp only [center,test,gain,shifted,amount,value,net,deficit,compareAt,push_zero]
  ring

variable {p} {w : p.E}
  {a b c r s t τ u v a' b' c' r' s' t' τ' : ℝ} (q : Rich p w δ ρ C η ε)

include q
theorem Rich.peak_positive : 0 < peak K ε := by
  have hδ := q.m.hd
  exact hδ.trans ((lt_div_iff₀ q.pos).mpr q.surplus |>.trans_le
      (p.le_peak q.fl q.eps.le q.focus.good))

theorem Rich.paid (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Paid p.N p.e p.i (Gauss.push w p.j u) (Gauss.push w p.k v) C :=
  ⟨by simpa only [push_zero,Sample.size] using q.pay (show |(0:ℝ)| ≤ 1 by norm_num),
    q.cycle.pay hu,q.cycle.cycle.pay hv⟩

theorem Rich.lower [Infinite K] (pr : Geom.AdmitsPrices K)
    (h : Close p.r p.s p.t a b c r s t ε C τ)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    p.test w u v a b c r s t ε ≤ p.gain w u v / p.size + peak K ε := by
  have hb := (q.paid hu hv).free q.fl pr p.he q.peak_positive.le h p.d
  rw [net,deficit,compareAt,h.tri.turn,h.tri.cycle.turn,h.tri.cycle.cycle.turn] at hb
  rw [Sample.test,Sample.gain,Sample.shifted]
  apply le_of_mul_le_mul_right _ q.pos
  rw [add_mul,div_mul_cancel₀ _ q.pos.ne',div_mul_cancel₀ _ q.pos.ne',Sample.size]
  linarith only [hb]

theorem Rich.corner [Infinite K] (pr : Geom.AdmitsPrices K)
    (h : Close p.r p.s p.t a b c r s t ε C τ)
    (h' : Close p.r p.s p.t a' b' c' r' s' t' ε C τ')
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    min (p.test w u v a b c r s t ε) (p.test w (-u) (-v) a' b' c' r' s' t' ε) ≤
      p.center w ε - p.amount ε + peak K ε := by
  have h1 := q.lower pr h hu hv
  have h2 := q.lower pr h' (show |-u| ≤ 1 by rwa [abs_neg]) (show |-v| ≤ 1 by rwa [abs_neg])
  have h3 := q.focus.gain q.fl u v
  rw [p.center_eq,add_sub_cancel_right]
  rcases le_total (p.gain w u v) (p.gain w (-u) (-v)) with hl|hl
  · rw [min_eq_left hl] at h3
    exact (min_le_left ..).trans (h1.trans (by gcongr;exact q.pos.le))
  rw [min_eq_right hl] at h3
  exact (min_le_right ..).trans (h2.trans (by gcongr;exact q.pos.le))

end BOne.Cell
