import BOne.LineSeed

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 800000
open scoped Classical Topology
namespace BOne.Line
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter

open Circle Geom TangentCone

def slope (a b c u v w : ℝ) :=
  (b^2*(1-v^2)+c^2*(1-w^2)-a^2*(1-u^2))/(2*b*c)-v*w

def envelope (a b c u v w r s t : ℝ) :=
  (Circle.chord (slope a b c u v w) s t + Circle.chord (slope b c a v w u) t r +
    Circle.chord (slope c a b w u v) r s)/2

def Lifted (K : Type) [Field K] :=
  ∀ {X : Type} [MetricSpace X] [CompleteSpace X] (M : Model K X)
    (E : Basis M.T) (f : Fan M.T) (a b c : ℝ), 0 < a → 0 < b → 0 < c →
    Median.stationary M.T a b c (E.rest M.cat f.x) (E.rest M.cat f.y) (E.rest M.cat f.z) →
    ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
      envelope a b c (E.coord f.x) (E.coord f.y) (E.coord f.z) r s t ≤ f.charge M.A r s t

theorem slope_eq {a b c u v w : ℝ} (hb : 0 < b) (hc : 0 < c) (he : a*u+b*v+c*w=0) :
    slope a b c u v w = cosine a b c := by
  rw [slope,cosine]
  field_simp
  linarith only [congrArg (fun x => x^2) (show a*u= -b*v-c*w by linarith only [he])]

theorem envelope_eq {a b c u v w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : a*u+b*v+c*w=0) (r s t : ℝ) :
    envelope a b c u v w r s t = trial a b c r s t := by
  rw [envelope,trial,slope_eq hb hc he,slope_eq hc ha (show b*v+c*w+a*u=0 by linarith only [he]),
    slope_eq ha hb (show c*w+a*u+b*v=0 by linarith only [he])]

variable {K X : Type} [Field K] [MetricSpace X] {T : ConeData X}
  (h : CATZero X) (p : X)

def newFan (f : Fan T) : Fan (coneData h p) :=
  ⟨send T h p f.x,send T h p f.y,send T h p f.z,
    (send_norm T h p _).trans f.hx,(send_norm T h p _).trans f.hy,(send_norm T h p _).trans f.hz⟩

theorem contract {A : Prices.Atlas K X} {B : Prices.Atlas K (TangentCone h p)}
    (limit : Tangent h p A B) (f : Fan T) {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    (newFan h p f).charge B r s t ≤ f.charge A r s t := by
  have he := limit.contract T {T.vertex,T.scale r f.x,T.scale s f.y,T.scale t f.z}
  rw [Finset.image_insert,Finset.image_insert,Finset.image_insert,Finset.image_singleton,base,
    send_scale T h p f.x hr.le,send_scale T h p f.y hs.le,send_scale T h p f.z ht.le] at he
  exact he

theorem coord_bound (f : Fan T) (E : Basis T) :
    E.coord f.x ∈ Set.Icc (-1:ℝ) 1 := by
  have l := Axis.lower T E.up f.x
  have u := Axis.upper T E.up f.x
  rw [E.len,f.len,mul_one] at l u
  exact ⟨l,u⟩

def returned [Infinite K] (hp : AdmitsPrices K) {A : Prices.Atlas K X}
    {B : Prices.Atlas K (TangentCone h p)} (limit : Tangent h p A B) :
    Model K (TangentCone h p) :=
  ⟨coneData h p,tangentCAT h p,B,limit.hom,hp B,gain_law _ _ limit.hom (hp B)⟩

end BOne.Line
