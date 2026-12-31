import BOne.CellTouch

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Scalar coordinates for a limiting sample. Their product
topology is used only through the component limits. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] {δ ρ C η ε : ℝ}

structure Profile where
  d : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  r : ℝ
  s : ℝ
  t : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ

def Profile.cycle (v : Profile) : Profile :=
  ⟨v.d,v.y,v.z,v.x,v.b,v.c,v.a,v.s,v.t,v.r,v.β,v.γ,v.α⟩

def Sample.photo (p : Sample K) (w : p.E) : Profile :=
  ⟨p.scale,level p.i w,level p.j w,level p.k w,
    Tilt.interior p.r p.s p.t,Tilt.interior p.s p.t p.r,Tilt.interior p.t p.r p.s,
    p.r,p.s,p.t,Tilt.opposite (p.M.T.pairing p.y p.z),
    Tilt.opposite (p.M.T.pairing p.z p.x),Tilt.opposite (p.M.T.pairing p.x p.y)⟩

def Series.photos (D : Series K δ ρ C ε) (n : ℕ) := (D.p n).photo (D.w n)

structure Follows (p : ℕ → Profile) (v : Profile) : Prop where
  d : Approaches (fun n => (p n).d) v.d
  x : Approaches (fun n => (p n).x) v.x
  y : Approaches (fun n => (p n).y) v.y
  z : Approaches (fun n => (p n).z) v.z
  a : Approaches (fun n => (p n).a) v.a
  b : Approaches (fun n => (p n).b) v.b
  c : Approaches (fun n => (p n).c) v.c
  r : Approaches (fun n => (p n).r) v.r
  s : Approaches (fun n => (p n).s) v.s
  t : Approaches (fun n => (p n).t) v.t
  α : Approaches (fun n => (p n).α) v.α
  β : Approaches (fun n => (p n).β) v.β
  γ : Approaches (fun n => (p n).γ) v.γ

structure Inside (v : Profile) (δ : ℝ) : Prop where
  d : v.d ∈ Set.Icc (0:ℝ) 1
  x : |v.x| ≤ radiusCap δ
  y : |v.y| ≤ radiusCap δ
  z : |v.z| ≤ radiusCap δ
  a : v.a ∈ Set.Icc (0:ℝ) (π-δ/2)
  b : v.b ∈ Set.Icc (0:ℝ) (π-δ/2)
  c : v.c ∈ Set.Icc (0:ℝ) (π-δ/2)
  r : v.r ∈ Set.Icc (0:ℝ) 1
  s : v.s ∈ Set.Icc (0:ℝ) 1
  t : v.t ∈ Set.Icc (0:ℝ) 1
  α : v.α ∈ Set.Icc (0:ℝ) π
  β : v.β ∈ Set.Icc (0:ℝ) π
  γ : v.γ ∈ Set.Icc (0:ℝ) π

variable {p : ℕ → Profile} {v : Profile}

theorem Follows.cycle (h : Follows p v) :
    Follows (fun n => (p n).cycle) v.cycle :=
  ⟨h.d,h.y,h.z,h.x,h.b,h.c,h.a,h.s,h.t,h.r,h.β,h.γ,h.α⟩

theorem Inside.cycle (h : Inside v δ) : Inside v.cycle δ :=
  ⟨h.d,h.y,h.z,h.x,h.b,h.c,h.a,h.s,h.t,h.r,h.β,h.γ,h.α⟩

theorem compact_profiles (h : ∀ n, Inside (p n) δ) :
    ∃ v, Inside v δ ∧ Follows p v := by
  obtain ⟨d,hd,td⟩ := select_real (fun n => (h n).d)
  obtain ⟨x,hx,tx⟩ := select_real (fun n => Set.mem_Icc.mpr (abs_le.mp (h n).x))
  obtain ⟨y,hy,ty⟩ := select_real (fun n => Set.mem_Icc.mpr (abs_le.mp (h n).y))
  obtain ⟨z,hz,tz⟩ := select_real (fun n => Set.mem_Icc.mpr (abs_le.mp (h n).z))
  obtain ⟨a,ha,ta⟩ := select_real (fun n => (h n).a)
  obtain ⟨b,hb,tb⟩ := select_real (fun n => (h n).b)
  obtain ⟨c,hc,tc⟩ := select_real (fun n => (h n).c)
  obtain ⟨r,hr,tr⟩ := select_real (fun n => (h n).r)
  obtain ⟨s,hs,ts⟩ := select_real (fun n => (h n).s)
  obtain ⟨t,ht,tt⟩ := select_real (fun n => (h n).t)
  obtain ⟨α,hα,tα⟩ := select_real (fun n => (h n).α)
  obtain ⟨β,hβ,tβ⟩ := select_real (fun n => (h n).β)
  obtain ⟨γ,hγ,tγ⟩ := select_real (fun n => (h n).γ)
  exact ⟨⟨d,x,y,z,a,b,c,r,s,t,α,β,γ⟩,
    ⟨hd,abs_le.mpr hx,abs_le.mpr hy,abs_le.mpr hz,ha,hb,hc,hr,hs,ht,hα,hβ,hγ⟩,
    ⟨td,tx,ty,tz,ta,tb,tc,tr,ts,tt,tα,tβ,tγ⟩⟩

theorem Rich.inside {p : Sample K} {w : p.E} (q : Rich p w δ ρ C η ε) :
    Inside (p.photo w) δ := by
  have h : p.r+p.s+p.t=1 := p.d.sum
  have h1 := p.d.hr
  have h2 := p.d.hs
  have h3 := p.d.ht
  exact ⟨⟨p.scale_bounds.1.le,p.scale_bounds.2⟩,q.bound,q.cycle.bound,q.cycle.cycle.bound,
    ⟨(interior_range ..).1,q.gap⟩,⟨(interior_range ..).1,q.cycle.gap⟩,
    ⟨(interior_range ..).1,q.cycle.cycle.gap⟩,⟨h1.le,show p.r ≤ 1 by linarith⟩,
    ⟨h2.le,show p.s ≤ 1 by linarith⟩,⟨h3.le,show p.t ≤ 1 by linarith⟩,
    opp_range _,opp_range _,opp_range _⟩

end BOne.Cell
