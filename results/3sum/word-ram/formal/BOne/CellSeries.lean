import BOne.CellGap
import BOne.CellMoving

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Each sample has its own ambient space. Only scalar parameters
are sent through a common limit. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] (p : Sample K) {δ ε η : ℝ} {ρ C : ℝ}
abbrev alongNat : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
abbrev lane : Filter ℕ := alongNat
abbrev Approaches (f : ℕ → ℝ) (z : ℝ) := Tendsto f lane (𝓝 z)

theorem select_real {f : ℕ → ℝ} {a b : ℝ} (h : ∀ n, f n ∈ Set.Icc a b) :
    ∃ x ∈ Set.Icc a b, Approaches f x :=
  isCompact_Icc.ultrafilter_le_nhds' (alongNat.map f)
    (show ∀ᶠ n in lane, f n ∈ Set.Icc a b from Eventually.of_forall h)

def speed (n : ℕ) := (1:ℝ)/(n+1)
theorem speed_pos (n : ℕ) : 0 < speed n := by unfold speed;positivity
theorem speed_lim : Approaches speed 0 :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)

structure Series (K : Type) [Field K] (δ ρ C ε : ℝ) where
  p : ℕ → Sample K
  w : ∀ n, (p n).E
  η : ℕ → ℝ
  valid : ∀ n, Rich (p n) (w n) δ ρ C (η n) ε
  shrink : Approaches η 0
  tend : Approaches (fun n => (p n).amount ε) (peak K ε)

theorem select_series (fl : Flat K) (L : Transform) (m : Margin δ ρ C) (he : 0 < ε)
    (u : (values K ε).Nonempty) (h : δ < peak K ε) : Nonempty (Series K δ ρ C ε) := by
  let η := fun n => min (ρ/8) (speed n)
  have h0 (n : ℕ) : 0 < η n := lt_min (by have := m.hr;positivity) (speed_pos n)
  have h1 (n : ℕ) : η n ≤ ρ/8 := min_le_left ..
  have lim : Approaches η 0 := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds speed_lim
      (fun n => (h0 n).le) (fun n => min_le_right ..)
  have hv (n : ℕ) : ∃ q : Sample K, (∃ w : q.E, Rich q w δ ρ C (η n) ε) ∧
      peak K ε - speed n ≤ q.amount ε := by
    obtain ⟨p,hp⟩ := near_peak u (max_lt h (sub_lt_self _ (speed_pos n)))
    obtain ⟨q,hq,w,hf⟩ := focus_exists fl he.le hp (h0 n) (by linarith only [h1 n,m.small])
    have hq' := (lt_div_iff₀ (show 0 < q.size from hf.good)).mpr hq
    exact ⟨q,⟨w,fl,L,m,he,h0 n,h1 n,hf,((mul_le_mul_of_nonneg_right
      (le_max_left ..) q.nonneg).trans_lt hq)⟩,((le_max_right ..).trans hq'.le)⟩
  choose p hp hn using hv
  choose w hw using hp
  refine ⟨p,w,η,hw,lim,?_⟩
  have ht := (tendsto_const_nhds (x:=peak K ε)).sub speed_lim
  rw [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds hn
    (fun n => (p n).le_peak fl he.le (hw n).focus.good)

def Series.cycle (D : Series K δ ρ C ε) : Series K δ ρ C ε where
  p n := (D.p n).cycle
  w := D.w
  η := D.η
  valid n := (D.valid n).cycle
  shrink := D.shrink
  tend := D.tend.congr' <| Eventually.of_forall fun n => ((D.p n).cycle_amount ε).symm

end BOne.Cell
