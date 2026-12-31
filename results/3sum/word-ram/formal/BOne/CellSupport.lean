import BOne.ArcSupport
import BOne.CellTile

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! The local test consists of two radial sector integrals and
two smooth one-point penalties. It keeps the old angles fixed. -/
open Gauss Real Tilt
variable {δ ρ C ε : ℝ} {v : Profile}

def obstacle (d a α x y ε : ℝ) :=
  -2*Gauss.sector d x y a + Gauss.sector d x y α -
    ε*(kernel d (x^2)+kernel d (y^2))

def Profile.offset (v : Profile) (ε : ℝ) :=
  solo v.d v.x - Gauss.sector v.d v.x v.x (Arc.gap v.a v.a) - ε*kernel v.d (v.x^2)

def Profile.circle (v : Profile) := Arc.Circle v.x v.y v.z v.a v.b v.c v.R

def Profile.free (v : Profile) (ε : ℝ) := 2*ε < v.r ∧ 2*ε < v.s ∧ 2*ε < v.t

theorem Interior.circle (q : Interior v δ ρ) (h : Tiled v) (ha : v.a < π/2) :
    v.circle :=
  ⟨h.positive,⟨q.pa,ha⟩,⟨q.pb,q.cycle.lt_pi⟩,⟨q.pc,q.cycle.cycle.lt_pi⟩,q.sum,h.tx,h.ty,h.tz⟩

theorem Contact.strong (q : Contact v δ ρ C ε) (h : v.circle) (f : v.free ε) :
    v.center ε = obstacle v.d v.a v.α v.y v.z ε + v.offset ε := by
  have ha := h.form q.inside.d
  rw [Profile.center,Profile.test,add_zero,add_zero,scoreTest,Arc.joint_sector q.inside.d h.yz,
    rate_eq q.triangle.hi f.1.le,rate_eq q.triangle.hj f.2.1.le,rate_eq q.triangle.hk f.2.2.le]
  unfold obstacle Profile.offset
  linarith only [ha]

def OpenBid (v : Profile) (ε C a b c : ℝ) :=
  Nearby v ε C a b c ∧ 2*ε < share a b c ∧ 2*ε < share b c a ∧ 2*ε < share c a b

theorem Contact.available (q : Contact v δ ρ C ε) (f : v.free ε) :
    ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (v.a,v.b,v.c), OpenBid v ε C x.1 x.2.1 x.2.2 := by
  let l := 𝓝 (v.a,v.b,v.c)
  have ha : Tendsto (fun x : ℝ × ℝ × ℝ => x.1) l (𝓝 v.a) := continuousAt_fst
  have hb : Tendsto (fun x : ℝ × ℝ × ℝ => x.2.1) l (𝓝 v.b) :=
    continuousAt_fst.comp continuousAt_snd
  have hc : Tendsto (fun x : ℝ × ℝ × ℝ => x.2.2) l (𝓝 v.c) :=
    continuousAt_snd.comp continuousAt_snd
  exact (q.toInterior.nearby q.he q.hc ha hb hc).and
    (((share_lim q.toInterior ha hb hc).eventually (lt_mem_nhds f.1)).and
    (((share_lim q.cycle.toInterior hb hc ha).eventually (lt_mem_nhds f.2.1)).and
      ((share_lim q.cycle.cycle.toInterior hc ha hb).eventually (lt_mem_nhds f.2.2))))

theorem Contact.cover (q : Contact v δ ρ C ε) (h : v.circle) (f : v.free ε) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 (0,0), ∃ a b c, Nearby v ε C a b c ∧ a+b+c=π ∧
      obstacle v.d v.a v.α (v.y+u.1) (v.z+u.2) ε + v.offset ε ≤
        v.bid ε u.1 u.2 a b c := by
  have ht : Tendsto (fun u : ℝ × ℝ => (v.y+u.1,v.z+u.2)) (𝓝 (0,0)) (𝓝 (v.y,v.z)) := by
    simpa using (show Continuous (fun u : ℝ × ℝ => (v.y+u.1,v.z+u.2)) by fun_prop).tendsto (0,0)
  filter_upwards [ht.eventually (h.vary (P:=OpenBid v ε C) (q.available f))] with u hu
  obtain ⟨a,b,c,R,H,⟨h1,h2,h3,h4⟩,he⟩ := hu
  have B := H.support q.inside.d h.ha he
  have g := h1.triangle H.sum
  refine ⟨a,b,c,h1,H.sum,?_⟩
  rw [Profile.bid,Profile.test,scoreTest,rate_eq g.hi h2.le,rate_eq g.hj h3.le,rate_eq g.hk h4.le,
    Arc.joint_sector q.inside.d H.yz]
  unfold obstacle Profile.offset
  linarith only [B]

end BOne.Cell
