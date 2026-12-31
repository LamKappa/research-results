import BOne.MedianExist
import Word3.GeomEnergy

/-! Passage to the completed tangent cone by the quadratic majorant
for each nonzero arm. All directions, including nonrepresented limits,
satisfy the resulting pairing inequality. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8200
set_option maxHeartbeats 750000
namespace BOne.Median
open OAI.HyperbolicObstruction Word3.Geom
variable {X : Type} [MetricSpace X] {a b c : ℝ}

def stationary (T : ConeData X) (a b c : ℝ) (x y z : X) :=
  ∀ u, a*T.pairing x u + b*T.pairing y u + c*T.pairing z u ≤ 0

theorem stationary_multiply (h : CATZero X) (x y z o : X)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : ∀ w, energy a b c x y z o ≤ energy a b c x y z w) :
    stationary (TangentCone.coneData h o) a b c
      (TangentCone.log h o x) (TangentCone.log h o y) (TangentCone.log h o z) := by
  let k := a+b+c
  have hk : 0 < k := by dsimp [k];positivity
  have hh : a/k+b/k+c/k=1 := by rw [←add_div,←add_div];exact div_self hk.ne'
  have mul (w : X) : energy (a/k) (b/k) (c/k) x y z w = energy a b c x y z w / k :=
    by unfold energy;ring
  have min' (w : X) :
      energy (a/k) (b/k) (c/k) x y z o ≤ energy (a/k) (b/k) (c/k) x y z w := by
    rw [mul,mul]
    exact div_le_div_of_nonneg_right (hm w) hk.le
  intro u
  have hv := tangent_variance h (by positivity) (by positivity) (by positivity)
    hh x y z o min' u
  rw [mul] at hv
  have he : energy (a/k) (b/k) (c/k) (TangentCone.log h o x)
      (TangentCone.log h o y) (TangentCone.log h o z) u =
      energy a b c (TangentCone.log h o x) (TangentCone.log h o y) (TangentCone.log h o z) u / k :=
    by unfold energy;ring
  rw [he] at hv
  field_simp at hv
  unfold ConeData.pairing
  rw [TangentCone.normSq_log,TangentCone.normSq_log,TangentCone.normSq_log]
  change _ ≤ (0:ℝ)
  rw [dist_comm _ u,dist_comm (TangentCone.log h o y) u,dist_comm (TangentCone.log h o z) u]
  dsimp only [energy,k] at hv
  change a * ((dist o x ^ 2 + dist (TangentCone.vertex h o) u ^ 2 - _) / _) + _ + _ ≤ _
  unfold ConeData.normSq
  change a*((dist o x^2+dist (TangentCone.vertex h o) u^2 - dist u (TangentCone.log h o x)^2)/2) +
    b*((dist o y^2+dist (TangentCone.vertex h o) u^2 - dist u (TangentCone.log h o y)^2)/2) +
    c*((dist o z^2+dist (TangentCone.vertex h o) u^2 - dist u (TangentCone.log h o z)^2)/2) ≤ 0
  linarith only [hv]

theorem weighted_center (v : Fin 3 → X) (o : X) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < dist o (v 0)) (hs : 0 < dist o (v 1)) (ht : 0 < dist o (v 2))
    (hm : ∀ w, load a b v o ≤ load a b v w) (w : X) :
    energy (a/dist o (v 0)) (b/dist o (v 1)) (b/dist o (v 2)) (v 0) (v 1) (v 2) o ≤
    energy (a/dist o (v 0)) (b/dist o (v 1)) (b/dist o (v 2)) (v 0) (v 1) (v 2) w := by
  have lift {d u g : ℝ} (hd : 0 < d) (hg : 0 < g) :
      g/d * d^2 + 2*(g*u-g*d) ≤ g/d * u^2 := by
    have he : g/d*u^2 - (g/d*d^2 + 2*(g*u-g*d)) = g/d*(u-d)^2 := by field_simp;ring
    exact sub_nonneg.mp (he.symm ▸ (by positivity))
  have f := hm w
  unfold load at f
  unfold energy
  linear_combination 2*f + lift (u:=dist w (v 0)) hr ha +
    lift (u:=dist w (v 1)) hs hb + lift (u:=dist w (v 2)) ht hb

def tip (h : CATZero X) (o x : X) :=
  (TangentCone.coneData h o).scale (dist o x)⁻¹ (TangentCone.log h o x)

theorem unit (h : CATZero X) (o x : X) (hp : 0 < dist o x) :
    (TangentCone.coneData h o).normSq (tip h o x) = 1 := by
  rw [tip,ConeData.normSq_scale _ (by positivity),TangentCone.normSq_log,
    ←mul_pow,inv_mul_cancel₀ hp.ne',one_pow]

theorem recover (h : CATZero X) (o x : X) (hp : 0 < dist o x) :
    (TangentCone.coneData h o).scale (dist o x) (tip h o x) = TangentCone.log h o x := by
  rw [tip,ConeData.scale_mul _ hp.le (by positivity),mul_inv_cancel₀ hp.ne',ConeData.scale_one]

theorem stationary_unit (h : CATZero X) (v : Fin 3 → X) (o : X) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < dist o (v 0)) (hs : 0 < dist o (v 1)) (ht : 0 < dist o (v 2))
    (hm : ∀ w, load a b v o ≤ load a b v w) :
    stationary (TangentCone.coneData h o) a b b
      (tip h o (v 0)) (tip h o (v 1)) (tip h o (v 2)) := by
  intro u
  have hq := stationary_multiply h _ _ _ o (by positivity) (by positivity) (by positivity)
    (weighted_center v o ha hb hr hs ht hm) u
  simp only [tip,ConeData.pairing_scale_left _ (inv_nonneg.mpr dist_nonneg),←mul_assoc]
  simpa only [div_eq_mul_inv] using hq

end BOne.Median
