import BOne.CircleExclude

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Radial Word3
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X}
  {a b c m r s t : ℝ} {σ ρ d : ℝ}
variable {M : Model K X} {A : Prices.Atlas K X}

/-! Reduction to the boundary of the stationary weights. Only
compact maximization over right or acute weight triangles is needed.
Every cutoff is selected after the putative violation. -/
variable [CompleteSpace X]

theorem compare (hp : Geom.AdmitsPrices K) (boundary : Boundary K)
    (M : Model K X) (f : Fan M.T) (hm : 0 < m) (hl : Legal m a b c)
    (hw : f.OK a b c) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    P a b c r s t ≤ f.charge M.A r s t := by
  by_contra! bad
  let F := f.charge M.A r s t
  let R := r+s+t
  have hR : 0 < R := by unfold R;positivity
  have h0 : 0 < code a b c r s t 1 F := by
    simpa only [code,sub_self,zero_mul,sub_zero,one_mul] using sub_pos.mpr bad
  have hc : ContinuousAt (fun u => code a b c r s t u F) 1 := by unfold code;fun_prop
  have hn : ∀ᶠ u in 𝓝[<] (1:ℝ), 0 < code a b c r s t u F ∧ u < 1 ∧ 0 < u :=
    ((hc.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds).and
      (Eventually.and self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ)<1 by norm_num))))
  obtain ⟨τ,htau,hu,hlo⟩ := hn.exists
  let k := (1-τ)/4
  have hk : 0 < k := div_pos (sub_pos.mpr hu) (by norm_num)
  have he := mul_pos (inv_pos.mpr hR) htau
  obtain ⟨ρ,hp',h1⟩ := exists_between (lt_min (allowance_pos hk) he)
  let n := min m (ρ^2/4)
  have hn' : 0 < n := by unfold n;positivity
  have hn1 : n < ρ^2/2 := (min_le_right _ _).trans_lt (by nlinarith only [sq_pos_of_pos hp'])
  have hm' : n ≤ m := min_le_left _ _
  have hq {z : ℝ} (h : Angle m z) : Angle n z := ⟨h.lo,h.hi,hm'.trans h.margin⟩
  have hl' : Legal n a b c := ⟨hq hl.x,hq hl.y,hq hl.z,hl.sum⟩
  have hne : {u ∈ allowed f n τ | ρ ≤ error f M.A u}.Nonempty := by
    refine ⟨(τ,(a,b,c),(R⁻¹*r,R⁻¹*s,R⁻¹*t)),?_,?_⟩
    · have hg : R⁻¹*r+R⁻¹*s+R⁻¹*t=1 := by rw [←mul_add,←mul_add];exact inv_mul_cancel₀ hR.ne'
      have H := (inv_pos.mpr hR).le
      exact ⟨⟨hlo.le,le_rfl⟩,⟨hl',hw⟩,mul_nonneg H hr.le,mul_nonneg H hs.le,
        mul_nonneg H ht.le,hg⟩
    change ρ ≤ code a b c (R⁻¹*r) (R⁻¹*s) (R⁻¹*t) τ _
    rw [normalize _ _ M.hom _ _ _ _ hr.le hs.le ht.le (inv_pos.mpr hR)]
    exact h1.le.trans (min_le_right _ _)
  obtain ⟨σ,_,_,_,_,_,_,hσ,H⟩ := compact_peak M.hom hn' hp' hn1 hu.le hne
  exact H.impossible boundary hp hk (by dsimp [k];linarith only [hσ])
    (h1.trans_le (min_le_left _ _))

end BOne.Circle
