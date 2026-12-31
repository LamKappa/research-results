import BOne.CellSector

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! The Euclidean patch of all horizontal coordinates and two
nonnegative vertical directions, including a collapsed or opposite
pair. A representation is chosen only to define the isometry.
Its value is independent of the choice. -/
open Planar WithLp
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable {x y : X} {p q : Plane}

def wedge (p q : Plane) := {z | ∃ r s : ℝ, 0 ≤ r ∧ s ∈ Set.Icc (0:ℝ) 1 ∧ z=arc p q r s}

theorem wedge_iff {z : Plane} :
    z ∈ wedge p q ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z=a • p+b • q := by
  constructor
  · rintro ⟨r,s,hr,hs,rfl⟩
    exact ⟨r*(1-s),r*s,mul_nonneg hr (sub_nonneg.mpr hs.2),mul_nonneg hr hs.1,
      by unfold arc along;module⟩
  rintro ⟨a,b,ha,hb,rfl⟩
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have eq : a=0 := by linarith
    have eu : b=0 := by linarith
    exact ⟨0,0,le_rfl,⟨le_rfl,zero_le_one⟩,by simp [eq,eu,arc]⟩
  refine ⟨a+b,b/(a+b),h.le,⟨div_nonneg hb h.le,(div_le_one h).mpr (by linarith)⟩,?_⟩
  rw [arc,along,smul_add,smul_smul,mul_div_cancel₀ _ h.ne']
  module

theorem wedge_convex : Convex ℝ (wedge p q) := by
  intro x hx y hy a b ha hb _
  obtain ⟨r,s,hr,hs,rfl⟩ := wedge_iff.mp hx
  obtain ⟨t,u,ht,hu,rfl⟩ := wedge_iff.mp hy
  exact wedge_iff.mpr ⟨a*r+b*t,a*s+b*u,by positivity,by positivity,by module⟩

theorem wedge_zero : (0:Plane) ∈ wedge p q := ⟨0,0,le_rfl,⟨le_rfl,zero_le_one⟩,by simp [arc]⟩
theorem wedge_left : p ∈ wedge p q := ⟨1,0,zero_le_one,⟨le_rfl,zero_le_one⟩,by simp [arc,along]⟩
theorem wedge_right : q ∈ wedge p q := ⟨1,1,zero_le_one,⟨zero_le_one,le_rfl⟩,by simp [arc,along]⟩

def patch (E : Type) (p q : Plane) := {z : Planar.Product E | z.snd ∈ wedge p q}

theorem patch_convex : Convex ℝ (patch E p q) := by
  intro u hu v hv a b ha hb hs
  exact wedge_convex (show u.snd ∈ wedge p q from hu)
    (show v.snd ∈ wedge p q from hv) ha hb hs

theorem patch_scale {u : Planar.Product E} (hu : u ∈ patch E p q) {r : ℝ} (hr : 0 ≤ r) :
    r • u ∈ patch E p q := by
  obtain ⟨a,b,ha,hb,e⟩ := wedge_iff.mp (show u.snd ∈ wedge p q from hu)
  change r • u.snd ∈ wedge p q
  rw [e]
  exact wedge_iff.mpr ⟨r*a,r*b,by positivity,by positivity,by module⟩

structure Realization (T : ConeData X) (h : CATZero X)
    (x y : X) (p q : Plane) where
  act : Plane → X
  eval : ∀ r s, 0 ≤ r → s ∈ Set.Icc (0:ℝ) 1 → act (arc p q r s) = sector h T x y r s

theorem Match.exists_chart (h : CATZero X) (w : Match T x y p q) :
    Nonempty (Realization T h x y p q) := by
  have choose (u : Plane) : ∃ z : X, ∀ r s, 0 ≤ r → s ∈ Set.Icc (0:ℝ) 1 →
      u=arc p q r s → z=sector h T x y r s := by
    by_cases hu : u ∈ wedge p q
    · obtain ⟨r,s,hr,hs,he⟩ := hu
      refine ⟨sector h T x y r s,fun a b ha hb e => ?_⟩
      exact dist_eq_zero.mp ((w.arc_dist h hr hs ha hb).trans (by rw [←he,←e,dist_self]))
    exact ⟨T.vertex,fun a b ha hb e => False.elim (hu ⟨a,b,ha,hb,e⟩)⟩
  choose g hg using choose
  exact ⟨⟨g,fun r s hr hs => hg _ _ _ hr hs rfl⟩⟩

end BOne.Cell
