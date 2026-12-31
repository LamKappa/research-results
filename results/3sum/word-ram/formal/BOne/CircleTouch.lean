import BOne.CircleInterior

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

theorem squares (_hm : 0 < m) (hl : Legal m a b c)
    (hs : 0 < s) (ht : 0 < t) (hd : d=height a s t) :
    (d/s)^2+(d/t)^2+2*cos a*(d/s)*(d/t) =
      cos b^2+cos c^2+2*cos a*cos b*cos c := by
  have h : d*chord (cos a) s t = s*t*sin a := by
    rw [hd,height,div_mul_cancel₀ _ (cpos hl.x.nonneg hs ht).ne']
  have hc := congrArg (fun x : ℝ => x^2) h
  simp only [mul_pow,chord_sq (show -1 ≤ cos a by linarith only [hl.x.nonneg]) hs.le ht.le] at hc
  have he := hl.gram
  have h1 := sin_sq_add_cos_sq a
  have h2 : cos b^2+cos c^2+2*cos a*cos b*cos c = sin a^2 := by linarith only [he,h1]
  rw [h2]
  field_simp
  linarith only [hc]

theorem bigger {x y z k : ℝ} (hk : 0 ≤ k) (hx : 0 < x) (hy : 0 < y) (_hz : 0 < z)
    (h : x < a) (eq : x^2+y^2+2*k*x*y = a^2+z^2+2*k*a*z) : z < y := by
  by_contra! he
  linarith only [eq,(sq_lt_sq₀ hx.le (hx.trans h).le).mpr h,
    pow_le_pow_left₀ hy.le he 2,
    mul_le_mul_of_nonneg_left (mul_le_mul h.le he hy.le (hx.trans h).le) hk]

theorem exact_radius {x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h1 : y^2+z^2+2*a*y*z=b^2+c^2+2*a*b*c)
    (h2 : z^2+x^2+2*b*z*x=c^2+a^2+2*b*c*a)
    (h3 : x^2+y^2+2*c*x*y=a^2+b^2+2*c*a*b) :
    x=a := by
  have he : x^2+z^2+2*b*x*z=a^2+c^2+2*b*a*c := by linarith only [h2]
  rcases lt_trichotomy x a with h|h|h
  · have l := bigger hc.le hx hy hb h h3
    have r := bigger hb.le hx hz hc h he
    exact (not_lt_of_ge r.le (bigger ha.le hb hc hz l h1.symm)).elim
  · exact h
  have l := bigger hc.le ha hb hy h h3.symm
  have r := bigger hb.le ha hc hz h he.symm
  exact (not_lt_of_ge r.le (bigger ha.le hy hz hc l h1)).elim

namespace Peak
variable [CompleteSpace X] {f : Fan M.T}
  (q : Peak f M.A m ρ σ a b c r s t) (boundary : Boundary K) (hp : Geom.AdmitsPrices K)
include q boundary hp

theorem radius : height a s t / r = cos a := by
  obtain ⟨hr,hs,ht⟩ := q.heights M.cat hp
  have hx := (q.acute boundary hp).cospos
  have hy := (q.rotate.acute boundary hp).cospos
  have hz := (q.rotate.rotate.acute boundary hp).cospos
  have hh := height_pos q.legal.x q.small hs ht
  exact exact_radius hx hy hz (div_pos hh hr) (div_pos hh hs) (div_pos hh ht)
    (squares q.small q.legal hs ht rfl)
    (squares q.small q.legal.cycle ht hr (q.balance boundary hp))
    (squares q.small q.legal.cycle.cycle hr hs
      ((q.balance boundary hp).trans (q.rotate.balance boundary hp)))

theorem common : r*cos a = s*cos b ∧ r*cos a = t*cos c := by
  obtain ⟨hr,hs,ht⟩ := q.heights M.cat hp
  have h1 := (div_eq_iff hr.ne').mp (q.radius boundary hp)
  have h2 := (div_eq_iff hs.ne').mp (q.rotate.radius boundary hp)
  have h3 := (div_eq_iff ht.ne').mp (q.rotate.rotate.radius boundary hp)
  constructor <;> linarith only [h1,h2,h3,q.balance boundary hp,q.rotate.balance boundary hp]

end Peak

end BOne.Circle
