import BOne.CircleVariation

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
include q boundary hp

theorem other_order (ha : a < π/2) (hc : m < sin c) :
    height c r s ≤ height a s t := by
  have h := q.rev.order boundary hp ha hc
  rwa [height_flip c s r,height_flip a t s] at h

theorem slack : m < sin a := by
  have hr := q.floor M.cat hp
  have hs := q.rotate.floor M.cat hp
  have ht := q.rotate.rotate.floor M.cat hp
  have hm : m < 1/2 := by
    have he : ρ ≤ 1 := by linarith only [hr,q.sum,q.s0,q.t0]
    linarith only [pow_le_one₀ q.δ.le he (n:=2),q.clear]
  refine q.legal.x.margin.lt_of_ne ?_
  intro he
  have h1 : a < π/2 := q.legal.x.hi.lt_of_ne (by
    intro e; rw [e,sin_pi_div_two] at he;linarith only [he,hm])
  have small : height a s t < ρ^2/2 := by
    have h2 := height_small q.legal.x q.small (q.δ.trans_le hs) (q.δ.trans_le ht)
    exact h2.trans_le ((mul_le_of_le_one_left (q.small.trans_le he.le).le
      (show t ≤ 1 by linarith only [q.sum,q.r0,q.s0])).trans (he.ge.trans q.clear.le))
  by_cases hb : 1/2 ≤ sin b
  · have hu := height_big q.δ q.legal.y ht hr (by linarith only [q.sum,q.s0]) hb
    exact small.not_ge (hu.trans (q.order boundary hp h1 (hm.trans_le hb)))
  have hc : 1/2 ≤ sin c := by
    by_contra! hlt
    linarith only [q.legal.total,pow_le_pow_left₀ (q.small.le.trans q.legal.x.margin) (he ▸ hm.le : sin a ≤ 1/2) 2,
      pow_le_pow_left₀ (q.small.le.trans q.legal.y.margin) (le_of_not_ge hb) 2,
      pow_le_pow_left₀ (q.small.le.trans q.legal.z.margin) hlt.le 2]
  have hu := height_big q.δ q.legal.z hr hs (by linarith only [q.sum,q.t0]) hc
  exact small.not_ge (hu.trans (q.other_order boundary hp h1 (hm.trans_le hc)))

theorem acute : OpenAngle m a := by
  refine ⟨q.legal.x.pos q.small,q.legal.x.hi.lt_of_ne ?_,q.slack boundary hp⟩
  intro ha
  have hb : b < π/2 := by linarith only [ha,q.legal.sum,q.legal.z.pos q.small]
  have hc : c < π/2 := by linarith only [ha,q.legal.sum,q.legal.y.pos q.small]
  obtain ⟨hr,hs,ht⟩ := q.heights M.cat hp
  have h1 := q.slack boundary hp
  have le := q.rotate.other_order boundary hp hb h1
  have le' := q.rotate.rotate.order boundary hp hc h1
  exact (cannot_right q.small q.legal hr hs ht le le').ne ha

theorem balance : height a s t = height b t r := by
  have h1 := q.acute boundary hp
  have h2 := q.rotate.acute boundary hp
  exact le_antisymm (q.rotate.other_order boundary hp h2.hi h1.margin)
    (q.order boundary hp h1.hi h2.margin)

end Peak

end BOne.Circle
