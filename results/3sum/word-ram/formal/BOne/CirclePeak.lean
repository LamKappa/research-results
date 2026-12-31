import BOne.CircleFeasible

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

structure Peak (f : Fan T) (A : Prices.Atlas K X) (m ρ σ a b c r s t : ℝ) : Prop where
  lo : 0 < σ
  hi : σ ≤ 1
  δ : 0 < ρ
  small : 0 < m
  clear : m < ρ^2 / 2
  legal : Legal m a b c
  good : f.OK a b c
  r0 : 0 ≤ r
  s0 : 0 ≤ s
  t0 : 0 ≤ t
  sum : r+s+t=1
  upper : f.Upper A m σ ρ
  tight : code a b c r s t σ (f.charge A r s t) = ρ

namespace Peak
variable {f : Fan T} (q : Peak f A m ρ σ a b c r s t)
include q
theorem rotate : Peak f.cycle A m ρ σ b c a s t r := by
  have h : s+t+r=1 := by linarith only [q.sum]
  refine ⟨q.lo,q.hi,q.δ,q.small,q.clear,q.legal.cycle,f.ok_cycle q.good,q.s0,q.t0,q.r0,
    h,q.upper.rotate,?_⟩
  have he := q.tight
  unfold code at he ⊢
  rwa [f.price_rot,P_cycle,show s+t+r=r+s+t by ring]

theorem rev : Peak f.swap A m ρ σ a c b r t s := by
  refine ⟨q.lo,q.hi,q.δ,q.small,q.clear,q.legal.swap,f.ok_swap q.good,q.r0,q.t0,q.s0,
    by linarith only [q.sum],q.upper.swap,?_⟩
  have he := q.tight
  unfold code P at he ⊢
  rw [f.price_rev,flip (cos a) t s,flip (cos c) s r,flip (cos b) r t]
  linarith only [he]

theorem gap : ρ ≤ P a b c r s t - f.charge A r s t := by
  have he := q.tight
  have hu := P_upper a b c q.r0 q.s0 q.t0
  unfold code at he
  apply le_of_mul_le_mul_left _ q.lo
  linarith only [he,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr q.hi),
    mul_le_of_le_one_left q.δ.le q.hi]

theorem floor (cat : CATZero X) (hp : Geom.AdmitsPrices K) : ρ ≤ r :=
  q.gap.trans (f.missing cat A hp q.small q.legal q.good q.r0 q.s0 q.t0)

theorem heights (cat : CATZero X) (hp : Geom.AdmitsPrices K) :
    0 < r ∧ 0 < s ∧ 0 < t :=
  ⟨q.δ.trans_le (q.floor cat hp),q.δ.trans_le (q.rotate.floor cat hp),
    q.δ.trans_le (q.rotate.rotate.floor cat hp)⟩

theorem perturb (cat : CATZero X) (hp : Geom.AdmitsPrices K) [CompleteSpace X]
    {N : Model K X} (hT : T=N.T) (hA : A=N.A) (boundary : Boundary K) :
    f.robust (sin a) (sin b) (sin c) := by
  subst T A
  by_contra bad
  obtain ⟨hr,hs,ht⟩ := q.heights cat hp
  have hh := boundary N f _ _ _ (q.small.trans_le q.legal.x.margin)
    (q.small.trans_le q.legal.y.margin) (q.small.trans_le q.legal.z.margin) q.good bad
    r s t hr hs ht
  rw [trial_eq q.small q.legal] at hh
  exact (q.δ.trans_le q.gap).not_ge (sub_nonpos.mpr hh)

theorem maximum {a' b' c' : ℝ} (hl : Legal m a' b' c') (hw : f.OK a' b' c') :
    P a' b' c' r s t ≤ P a b c r s t := by
  have h := q.upper _ _ _ hl hw r s t q.r0 q.s0 q.t0
  have e := q.tight
  unfold code at h e
  rw [q.sum,mul_one] at h
  rw [q.sum] at e
  linarith only [h,e]

end Peak

end BOne.Circle
