import BOne.CircleCompact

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

variable {f : Fan T}
def UpperOne (f : Fan T) (A : Prices.Atlas K X) (m σ ρ : ℝ) :=
  ∀ a b c, Legal m a b c → f.OK a b c → ∀ r s t : ℝ,
    0 ≤ r → 0 ≤ s → 0 ≤ t → r+s+t=1 →
    code a b c r s t σ (f.charge A r s t) ≤ ρ

theorem normalize (f : Fan T) (A : Prices.Atlas K X) (hom : Homogeneous T A)
    (a b c σ : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 < d) :
    code a b c (d*r) (d*s) (d*t) σ (f.charge A (d*r) (d*s) (d*t)) =
      d*code a b c r s t σ (f.charge A r s t) := by
  rw [code,P_scale _ _ _ _ _ _ hd,f.charge_scale _ hom hr hs ht hd,code]
  ring

theorem normalize_upper (hom : Homogeneous T A) (hu : UpperOne f A m σ ρ)
    (hp : 0 < σ) : f.Upper A m σ ρ := by
  intro a b c hl hw r s t hr hs ht
  rcases (add_nonneg (add_nonneg hr hs) ht).eq_or_lt with he|he
  · have hn := mul_nonneg hp.le (f.charge_nonneg A r s t)
    rw [code,←he]
    linarith only [P_upper a b c hr hs ht,he,hn]
  let L := r+s+t
  have hd : 0 < L⁻¹ := inv_pos.mpr he
  have q := hu _ _ _ hl hw _ _ _ (mul_nonneg hd.le hr) (mul_nonneg hd.le hs)
    (mul_nonneg hd.le ht) (by rw [←mul_add,←mul_add];exact inv_mul_cancel₀ he.ne')
  rw [normalize _ _ hom _ _ _ _ hr hs ht hd,inv_mul_le_iff₀ he,mul_comm L] at q
  exact q

theorem compact_peak (hom : Homogeneous T A) (hm : 0 < m) (hd : 0 < ρ) (sm : m < ρ^2/2)
    {τ : ℝ} (htau : τ ≤ 1)
    (hne : {u ∈ allowed f m τ | ρ ≤ error f A u}.Nonempty) :
    ∃ σ a b c r s t, σ ≤ τ ∧ Peak f A m ρ σ a b c r s t := by
  obtain ⟨⟨σ,⟨a,b,c⟩,r,s,t⟩,⟨⟨⟨h0,h1⟩,⟨hl,hw⟩,hr,hs,ht,hq⟩,h2⟩,min'⟩ :=
    (compact_bad f m τ ρ A).exists_isMinOn hne continuous_fst.continuousOn
  change Legal m a b c at hl
  change f.OK a b c at hw
  change 0 ≤ r at hr
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  change r+s+t=1 at hq
  change 0 ≤ σ at h0
  change σ ≤ τ at h1
  change ρ ≤ code a b c r s t σ (f.charge A r s t) at h2
  have hp : 0 < σ := by
    refine h0.lt_of_ne ?_
    intro e
    rw [←e,code] at h2
    linarith only [h2,hd,P_upper a b c (r:=r) (s:=s) (t:=t) hr hs ht]
  have hu : UpperOne f A m σ ρ := by
    intro l k j la we x y z xo yo zo total
    by_contra! bad
    have hu : ContinuousAt (fun w => code l k j x y z w (f.charge A x y z)) σ := by
      unfold code
      fun_prop
    have hh := hu.eventually (lt_mem_nhds bad)
    have he : ∀ᶠ t in 𝓝[<] σ, (ρ < code l k j x y z t (f.charge A x y z)) ∧ 0 < t ∧ t < σ :=
      (hh.filter_mono nhdsWithin_le_nhds).and
        (Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)) self_mem_nhdsWithin)
    obtain ⟨w,hb,hp',hls⟩ := he.exists
    have mem : (w,(l,k,j),(x,y,z)) ∈ {u ∈ allowed f m τ | ρ ≤ error f A u} := by
      constructor
      · exact ⟨⟨hp'.le,hls.le.trans h1⟩,⟨la,we⟩,xo,yo,zo,total⟩
      · change ρ ≤ code l k j x y z w (f.charge A x y z)
        exact hb.le
    have mn : σ ≤ w := min' mem
    exact hls.not_ge mn
  exact ⟨σ,a,b,c,r,s,t,h1,hp,h1.trans htau,hd,hm,sm,hl,hw,hr,hs,ht,hq,
    normalize_upper hom hu hp, le_antisymm (hu a b c hl hw r s t hr hs ht hq) h2⟩

end BOne.Circle
