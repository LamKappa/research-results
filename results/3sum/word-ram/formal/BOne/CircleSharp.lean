import BOne.CircleBound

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

theorem angles (hb : 0 < b) (hle : b ≤ a) (ha : a^2 < 2*b^2) :
    ∃ m u v k : ℝ, 0 < m ∧ Legal m u v v ∧ 0 < k ∧
      sin u=k*a ∧ sin v=k*b := by
  have ah := hb.trans_le hle
  let u := a/(2*b)
  let v := arccos u
  have hu : 0 < u := by dsimp [u];positivity
  have hu1 : u < 1 := by
    unfold u
    rw [div_lt_one (by positivity)]
    nlinarith only [ha,hb,ah,sq_pos_of_pos hb]
  have ev : cos v=u := cos_arccos (by linarith only [hu]) hu1.le
  have hv : v < π/2 := arccos_lt_pi_div_two.mpr hu
  have hv' : 0 < v := arccos_pos.mpr hu1
  have h2 : 0 < π-2*v := by linarith
  have h3 : 0 < cos (π-2*v) := by
    rw [cos_pi_sub,cos_two_mul,ev]
    unfold u
    field_simp
    nlinarith only [ha,hb,sq_pos_of_pos hb]
  have h4 : π-2*v ≤ π/2 := by
    by_contra! bad
    have hh := cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/2)
      (show π-2*v ≤ π by linarith) bad
    rw [cos_pi_div_two] at hh
    linarith
  have hs := sin_pos_of_pos_of_lt_pi hv' (by linarith only [hv,pi_pos])
  have ht := sin_pos_of_pos_of_lt_pi h2 (by linarith only [h4,pi_pos])
  refine ⟨min (sin (π-2*v)) (sin v),π-2*v,v,sin v/b,lt_min ht hs,
    ⟨⟨h2.le,h4,min_le_left _ _⟩,⟨hv'.le,hv.le,min_le_right _ _⟩,
      ⟨hv'.le,hv.le,min_le_right _ _⟩,by ring⟩,
    div_pos hs hb,?_,(div_mul_cancel₀ _ hb.ne').symm⟩
  rw [sin_pi_sub,sin_two_mul,ev]
  unfold u
  field_simp

theorem cosine_scale {k : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    cosine (k*c) (k*a) (k*b) = cosine c a b := by
  rw [cosine,cosine]
  field_simp

theorem equal_arms (ha : 0 < a) (hb : 0 < b) (r s t : ℝ) :
    trial a b b r s t = Median.half a b r s t := by
  have he (x y z u v : ℝ) : chord (cosine z x y) u v = Median.edge x y z u v := by
    unfold chord cosine Median.edge
    congr 1
    ring
  rw [trial,Median.half,flip (cosine b b a),show cosine b b a=cosine b a b by
    unfold cosine;field_simp;ring,he b b a,he a b b,he a b b]
  ring

theorem Boundary.sharp (q : Boundary K) (hp : Geom.AdmitsPrices K) : Sharp K := by
  intro Y _ _ N x y z hx hy hz a b hb hle ha stat r s t hr hs ht
  let f : Fan N.T := ⟨x,y,z,hx,hy,hz⟩
  obtain ⟨m,u,v,k,hm,hl,hk,hu,hv⟩ := angles hb hle ha
  have ok : f.OK u v v := by
    intro w
    change sin u * N.T.pairing x w + sin v*N.T.pairing y w+sin v*N.T.pairing z w ≤ 0
    rw [hu,hv]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hk.le (stat w)]
  have h := compare hp q N f hm hl ok hr hs ht
  have h0 := hb.trans_le hle
  rw [←trial_eq hm hl,hu,hv,trial,cosine_scale hk hb hb,cosine_scale hk hb h0,
    cosine_scale hk h0 hb] at h
  rw [←equal_arms h0 hb]
  exact h

end BOne.Circle
