import BOne.CellSupport

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Reduction to strict curvature at fixed angles with an
arbitrarily small smooth penalty. The shapes may vary as well. -/
open Gauss Real Tilt
variable {δ ρ C ε : ℝ} {v : Profile}

def Locked (d a α x y ε : ℝ) :=
  ∀ᶠ u : ℝ × ℝ in 𝓝 (0,0),
    min (obstacle d a α (x+u.1) (y+u.2) ε) (obstacle d a α (x+ -u.1) (y+ -u.2) ε) ≤
      obstacle d a α x y ε

structure Admissible (d a α x y : ℝ) : Prop where
  dimension : d ∈ Set.Icc (0:ℝ) 1
  angle : a ∈ Set.Ioo (0:ℝ) (π/2)
  actual : α ∈ Set.Icc (0:ℝ) a
  total : 0 < x+y
  left : 0 < x + cos a*y
  right : 0 < y + cos a*x

def Curvature :=
  ∀ {d a α x y : ℝ} {f g h i j e : ℕ → ℝ}, Admissible d a α x y →
    Approaches f d → Approaches g a → Approaches h α → Approaches i x → Approaches j y →
    Approaches e 0 → (∀ᶠ n in lane, Admissible (f n) (g n) (h n) (i n) (j n)) →
    ∀ᶠ n in lane, ¬ Locked (f n) (g n) (h n) (i n) (j n) (e n)

theorem Contact.locked (q : Contact v δ ρ C ε) (h : v.circle) (f : v.free ε) :
    Locked v.d v.a v.α v.y v.z ε := by
  have ht : Tendsto (fun u : ℝ × ℝ => (-u.1,-u.2)) (𝓝 (0,0)) (𝓝 (0,0)) := by
    simpa using (show Continuous (fun u : ℝ × ℝ => (-u.1,-u.2)) by fun_prop).tendsto (0,0)
  have h1 : ContinuousAt (fun u : ℝ × ℝ => |u.1|) (0,0) := by fun_prop
  have h2 : ContinuousAt (fun u : ℝ × ℝ => |u.2|) (0,0) := by fun_prop
  have hg : |(0:ℝ)| < 1 := by norm_num
  filter_upwards [q.cover h f,ht.eventually (q.cover h f),h1.eventually (gt_mem_nhds hg),
    h2.eventually (gt_mem_nhds hg)] with u hu hv hu' hv'
  obtain ⟨a,b,c,H,E,b1⟩ := hu
  obtain ⟨a',b',c',H',E',b2⟩ := hv
  have h3 := q.xTest u.1 u.2 a b c a' b' c' H E H' E' hu'.le hv'.le
  rw [q.strong h f] at h3
  rcases le_total (v.bid ε u.1 u.2 a b c) (v.bid ε (-u.1) (-u.2) a' b' c') with h4|h4
  · rw [min_eq_left h4] at h3
    exact (min_le_left ..).trans (le_of_add_le_add_right (b1.trans h3))
  rw [min_eq_right h4] at h3
  exact (min_le_right ..).trans (le_of_add_le_add_right (b2.trans h3))

theorem normal_pos {a b c x y R : ℝ} (hr : 0 < R) (ha : a ∈ Set.Ioo (0:ℝ) (π/2))
    (hc : c ∈ Set.Ioo (0:ℝ) π) (hs : a+b+c=π) (hx : x=R*cos b) (hy : y=R*cos c) :
    0 < x+cos a*y := by
  have h := sin_pos_of_pos_of_lt_pi ha.1 (by linarith only [ha.2,pi_pos])
  have k := sin_pos_of_pos_of_lt_pi hc.1 hc.2
  rw [hx,hy,show b=π-(a+c) by linarith only [hs],cos_pi_sub,cos_add]
  linarith only [mul_pos hr (mul_pos h k)]

theorem Interior.admissible (q : Interior v δ ρ) (h : v.circle) :
    Admissible v.d v.a v.α v.y v.z :=
  ⟨q.inside.d,h.ha,⟨q.inside.α.1,q.ax⟩,h.yz,
    normal_pos h.pos h.ha h.hc h.sum h.hy h.hz,
    normal_pos h.pos h.ha h.hb (by linarith only [q.sum] : v.a+v.c+v.b=π) h.hz h.hy⟩

end BOne.Cell
