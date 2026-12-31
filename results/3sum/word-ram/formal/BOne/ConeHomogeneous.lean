import BOne.ConeRadial

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! One homogeneous contraction simultaneously for all finite
configurations, obtained from an ultrafilter on a common sequence. -/
variable {X K : Type} [MetricSpace X] [Field K] (T : ConeData X)
  (A : Prices.Atlas K X)

theorem homogenize :
    ∃ B : Prices.Atlas K X, Homogeneous T B ∧
      ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
        (x : S → X) (U : Tensor K S), B.price x U ≤ A.price x U := by
  let c (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have cp (n) : 0 < c n := by dsimp [c];positivity
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have lim : Tendsto c (l : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have hd (x y : X) :
      Tendsto (fun n => (c n)⁻¹ * dist (T.scale (c n) x) (T.scale (c n) y))
        (l : Filter ℕ) (𝓝 (dist x y)) := by
    refine tendsto_const_nhds.congr ?_
    intro n
    rw [distance T (cp n).le,inv_mul_cancel_left₀ (cp n).ne']
  obtain ⟨B,hB⟩ := Prices.Atlas.scaled_limit l (fun _ => X) (fun _ => A)
    (fun n => T.scale (c n)) (fun n => (c n)⁻¹) (fun n => inv_nonneg.mpr (cp n).le) hd
  have hb {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (x : S → X)
      (U : Tensor K S) (r : ℝ) (hr : 0 < r) :
      B.price (T.scale r ∘ x) U ≤ r*B.price x U := by
    apply ge_of_tendsto ((hB x U).const_mul r)
    apply Eventually.of_forall
    intro m
    apply le_of_tendsto (hB (T.scale r ∘ x) U)
    have hl : Tendsto (fun n => c n*r) (l : Filter ℕ) (𝓝 0) := by
      simpa only [zero_mul] using lim.mul_const r
    filter_upwards [hl.eventually_le_const (cp m)] with n hn
    have hs := mul_le_mul_of_nonneg_left
      (decreasing T A x U (mul_pos (cp n) hr) (cp m) hn) hr.le
    unfold Function.comp at hs ⊢
    have eq : (fun i => T.scale (c n) (T.scale r (x i))) =
      fun i => T.scale (c n*r) (x i) := funext fun i => T.scale_mul (cp n).le hr.le _
    rw [eq]
    exact le_trans (le_of_eq (by rw [mul_inv_rev,←mul_assoc,←mul_assoc,
      mul_inv_cancel₀ hr.ne',one_mul])) hs
  refine ⟨B,?_,?_⟩
  · intro S _ _ _ v U r hr
    apply le_antisymm (hb v U r hr)
    have hh := hb (T.scale r ∘ v) U r⁻¹ (inv_pos.mpr hr)
    have eq : T.scale r⁻¹ ∘ T.scale r ∘ v = v := by
      funext i
      rw [Function.comp_apply,Function.comp_apply,T.scale_mul (by positivity) hr.le,
        inv_mul_cancel₀ hr.ne',T.scale_one]
    rw [eq] at hh
    exact (le_inv_mul_iff₀ hr).mp hh
  intro S _ _ _ v U
  apply le_of_tendsto (hB v U)
  filter_upwards [lim.eventually_le_const one_pos] with n hn
  simpa only [inv_one,one_mul,show T.scale 1 ∘ v = v from funext (fun i => T.scale_one _)]
    using! decreasing T A v U (cp n) one_pos hn

end BOne.Radial
