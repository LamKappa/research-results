import BOne.AxisPull

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! Shortening a conditioning list toward the point of return. -/
open TangentCone
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X} {h : CATZero X}
    {p x y : X} {S : Finset X} {A : Prices.Atlas K X}
    {B : Prices.Atlas K (TangentCone h p)} (limit : Tangent h p A B)

theorem shorter (h : CATZero X) (A : Prices.Atlas K X) (disc : Disciplined A)
    (hs : p ∈ S) (z : X) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    inc A S z ≤ inc A (S.image (fun q => h.segment p q r)) z := by
  refine diminish A disc ((show S.Nonempty from ⟨p,hs⟩).image _) ?_ _
  intro w hw
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
  exact ⟨p,hs,q,hq,r,hr.1,hr.2,h.segment_left _ _ hr,h.segment_right _ _ hr⟩

include limit

theorem Tangent.difference (hne : S.Nonempty) (q : X) :
    Tendsto (fun r => inc A (S.image (fun z => h.segment p z r)) (h.segment p q r) / r)
      (𝓝[>] 0) (𝓝 (inc B (S.image (log h p)) (log h p q))) := by
  have hl := (limit.set_limit (insert q S) (insert_nonempty _ _)).sub (limit.set_limit S hne)
  simpa only [inc,image_insert,div_eq_inv_mul,mul_sub] using hl

theorem Tangent.bound (disc : Disciplined A) (S : Finset X)
    (e : ∀ z, T.pairing x z+T.pairing y z = 0) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    c*(Diagonal.cost A (insert p S) - Diagonal.cost A (insert (slide T h p y s) S)) ≤
      s*inc B ((insert p S).image (log h p)) ((coneData h p).scale c (send T h p x)) := by
  have hx : Horizontal T x := ⟨_,e⟩
  have e1 : (coneData h p).scale c (send T h p x) = log h p (slide T h p x c) :=
    (send_scale T h p x hc.le).symm.trans ((hx.mul hc.le).transport h p)
  rw [e1]
  refine ge_of_tendsto ((limit.difference (insert_nonempty p S) _).const_mul s) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with r hr hu
  have hr : 0 < r := hr
  have h1 : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr.le,hu.le⟩
  rw [hx.along h p hc h1,←mul_div_assoc,le_div_iff₀ hr]
  apply le_trans _ (mul_le_mul_of_nonneg_left (shorter h A disc (mem_insert_self p S)
    (slide T h p x (r*c)) h1) hs.le)
  exact le_trans (le_of_eq (by ring)) (secant h A S p e (mul_pos hr hc) hs)

end BOne.Axis
