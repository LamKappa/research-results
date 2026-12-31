import BOne.CellObstruction

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

open Gauss Real Tilt
variable {δ ρ C ε : ℝ} {v : Profile}

theorem Family.rule (D : Family δ ρ C) (q : Curvature) (ha : D.v.a < π/2) : False := by
  have hl : ∀ᶠ n in lane, (D.p n).circle := by
    filter_upwards [D.limit.a.eventually (gt_mem_nhds ha),D.tiled] with n h1 h2
    exact (D.contact n).circle h2 h1
  have h := q (D.interior.admissible (D.interior.circle D.closed ha))
    D.limit.d D.limit.a D.limit.α D.limit.y D.limit.z D.zero
    (hl.mono fun n hn => (D.contact n).admissible hn)
  obtain ⟨n,hn,hm,hr,hs,ht⟩ :=
    (h.and (hl.and (D.loose.and (D.cycle.loose.and D.cycle.cycle.loose)))).exists
  exact hn ((D.contact n).locked hm ⟨hr,hs,ht⟩)

theorem Curvature.exclude (q : Curvature) : Exclusion := by
  intro δ ρ C D
  rcases lt_or_ge D.v.a (π/2) with h1|h1
  · exact D.rule q h1
  rcases lt_or_ge D.v.b (π/2) with h2|h2
  · exact D.cycle.rule q h2
  have h : D.v.c < π/2 := by linarith only [h1,h2,pi_pos,D.valid.sum]
  exact D.cycle.cycle.rule q h

end BOne.Cell
