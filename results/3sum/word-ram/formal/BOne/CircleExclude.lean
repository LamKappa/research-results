import BOne.CircleProfit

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

namespace Peak
variable [CompleteSpace X] {f : Fan M.T}
  (q : Peak f M.A m ρ σ a b c r s t) (boundary : Boundary K) (hp : Geom.AdmitsPrices K)

omit [CompleteSpace X] in
include q hp in
theorem offer {x y : ℝ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (he : ∃ u v, (Legal m a u v ∧ f.OK a u v) ∧ y*cos u=x*cos v) :
    constant a σ ρ r - d*obstacle (cos a) f.axial σ ρ x y ≤
      σ*f.benefit M.A r d x y := by
  obtain ⟨u,v,⟨hl,hw⟩,hq⟩ := he
  have hu := q.upper _ _ _ hl hw r (d/x) (d/y) q.r0 (by positivity) (by positivity)
  have eq : d/x*cos u=d/y*cos v := by
    field_simp
    linarith only [hq]
  have hl' := tangent_support q.small hl r (div_pos hd hx) (div_pos hd hy) eq
  have h0 := f.angle_order M.cat q.small q.legal q.good
  rw [←sub_nonpos,←identity M.cat M.A hp f h0 _ _ _ hd hx hy]
  unfold code at hu
  linarith only [hu,hl']

include q boundary hp
theorem central (hd : d = r*cos a) :
    constant a σ ρ r - d*obstacle (cos a) f.axial σ ρ (cos b) (cos c) =
      σ*f.benefit M.A r d (cos b) (cos c) := by
  have hb := (q.rotate.acute boundary hp).cospos
  have hc := (q.rotate.rotate.acute boundary hp).cospos
  have hd' : 0 < d := hd.symm ▸ mul_pos (q.heights M.cat hp).1 (q.acute boundary hp).cospos
  have hu := q.tight
  have h0 := f.angle_order M.cat q.small q.legal q.good
  rw [←sub_eq_zero,←identity M.cat M.A hp f h0 _ _ _ hd' hb hc]
  obtain ⟨hs,ht⟩ := q.common boundary hp
  rw [(div_eq_iff hb.ne').mpr (hd.trans hs),(div_eq_iff hc.ne').mpr (hd.trans ht),
    ←q.exact_support boundary hp]
  unfold code at hu
  rw [q.sum] at hu ⊢
  linarith only [hu]

theorem no_contact (hs : s ≤ r) (ht : t ≤ r) {k : ℝ} (hk : 0 < k) (hh : k ≤ (1-σ)/4)
    (hw : ρ < allowance k) : False := by
  have ha := q.acute boundary hp
  have hb := (q.rotate.acute boundary hp).cospos
  have hc := (q.rotate.rotate.acute boundary hp).cospos
  let d := r*cos a
  have hd : 0 < d := mul_pos (q.heights M.cat hp).1 ha.cospos
  have h0 := f.angle_order M.cat q.small q.legal q.good
  have box : Box (cos a) f.axial σ ρ k (cos b) (cos c) :=
    ⟨ha.cospos.le,q.pivot_cos boundary hp hs ht,h0,f.axial_le,q.lo.le,q.hi,q.δ.le,hk,
      ⟨hh.trans (q.cutoff boundary hp hs),cos_le_one _⟩,
      ⟨hh.trans (q.rev.cutoff boundary hp ht),cos_le_one _⟩,hw⟩
  have ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (cos b,cos c),
      0 < p.1 ∧ 0 < p.2 ∧
      constant a σ ρ r - d*obstacle (cos a) f.axial σ ρ p.1 p.2 ≤
        σ*f.benefit M.A r d p.1 p.2 := by
    have hx : ∀ᶠ p : ℝ × ℝ in 𝓝 (cos b,cos c), 0 < p.1 :=
      (continuous_fst.tendsto _).eventually (lt_mem_nhds hb)
    have hy : ∀ᶠ p : ℝ × ℝ in 𝓝 (cos b,cos c), 0 < p.2 :=
      (continuous_snd.tendsto _).eventually (lt_mem_nhds hc)
    filter_upwards [hx,hy,q.vary boundary hp] with p hx' hy' he
    exact ⟨hx',hy',q.offer hp hd hx' hy' he⟩
  obtain ⟨l,u,j,w,v,⟨hl,hu,h₁⟩,⟨hj,hw,h₂⟩,hv,hb',hc',ht₁,ht₂⟩ :=
    box.bump (fun x y => 0 < x ∧ 0 < y ∧ constant a σ ρ r -
      d*obstacle (cos a) f.axial σ ρ x y ≤ σ*f.benefit M.A r d x y) ev
  have bound := f.benefit_monotone M.A M.gains r hd hl hu hj hw hv
  rw [hb',hc'] at bound
  have hq := q.central boundary hp (d:=d) rfl
  apply bound.not_gt
  refine lt_min ((mul_lt_mul_iff_right₀ q.lo).mp ?_) ((mul_lt_mul_iff_right₀ q.lo).mp ?_)
  · linarith only [h₁,hq,mul_lt_mul_of_pos_left ht₁ hd]
  linarith only [h₂,hq,mul_lt_mul_of_pos_left ht₂ hd]

theorem impossible {k : ℝ} (hk : 0 < k) (hh : k ≤ (1-σ)/4) (hw : ρ < allowance k) :
    False := by
  rcases le_total s r with hs|hs
  · rcases le_total t r with ht|ht
    · exact q.no_contact boundary hp hs ht hk hh hw
    exact q.rotate.rotate.no_contact boundary hp ht (hs.trans ht) hk hh hw
  rcases le_total t s with ht|ht
  · exact q.rotate.no_contact boundary hp ht hs hk hh hw
  exact q.rotate.rotate.no_contact boundary hp (hs.trans ht) ht hk hh hw
end Peak

end BOne.Circle
