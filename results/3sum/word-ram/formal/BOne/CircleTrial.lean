import BOne.CircleAngles
import BOne.Sharp
import BOne.AxisPair

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real

/-! A fixed triple, its three rotations, and the precise boundary
comparison needed for the angular variation. The angles used here
are the interior angles of the weight triangle. -/
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Radial Word3

def cosine (a b c : ℝ) := (b^2+c^2-a^2)/(2*b*c)
def P (a b c r s t : ℝ) :=
  (chord (cos a) s t + chord (cos b) t r + chord (cos c) r s)/2
def trial (a b c r s t : ℝ) :=
  (chord (cosine a b c) s t + chord (cosine b c a) t r + chord (cosine c a b) r s)/2

variable {X K : Type} [MetricSpace X] [Field K]

structure Fan (T : ConeData X) where
  x : X
  y : X
  z : X
  hx : T.normSq x=1
  hy : T.normSq y=1
  hz : T.normSq z=1

namespace Fan
variable {T : ConeData X} (f : Fan T)

def cycle : Fan T := ⟨f.y,f.z,f.x,f.hy,f.hz,f.hx⟩
def swap : Fan T := ⟨f.x,f.z,f.y,f.hx,f.hz,f.hy⟩

def holds (a b c : ℝ) := Median.stationary T a b c f.x f.y f.z

def robust (a b c : ℝ) :=
  ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (a,b,c), f.holds q.1 q.2.1 q.2.2

def charge (A : Prices.Atlas K X) (r s t : ℝ) :=
  Diagonal.cost A {T.vertex,T.scale r f.x,T.scale s f.y,T.scale t f.z}

def axial := -T.pairing f.y f.z

theorem len : dist T.vertex f.x=1 := by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [←ConeData.normSq,f.hx,one_pow]

theorem edge {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (T.scale s f.y) (T.scale t f.z) = chord f.axial s t := by
  have he := T.dist_sq (T.scale s f.y) (T.scale t f.z)
  rw [T.pairing_scale hs ht,T.normSq_scale hs,T.normSq_scale ht,f.hy,f.hz] at he
  have hh : s^2+t^2+2*f.axial*s*t = dist (T.scale s f.y) (T.scale t f.z)^2 := by
    rw [he,axial];ring
  rw [chord,hh,Real.sqrt_sq dist_nonneg]

theorem axial_le : f.axial ≤ 1 := by
  have q := Axis.lower T f.y f.z
  have hy : dist T.vertex f.y = 1 := f.cycle.len
  have hz : dist T.vertex f.z = 1 := f.cycle.cycle.len
  rw [hy,hz] at q
  unfold axial
  linarith

theorem rotate {a b c : ℝ} (h : f.holds a b c) : f.cycle.holds b c a := by
  intro u
  dsimp only [cycle]
  linarith only [h u]

theorem reverse {a b c : ℝ} (h : f.holds a b c) : f.swap.holds a c b := by
  intro u
  dsimp only [swap]
  linarith only [h u]

theorem price_rot (A : Prices.Atlas K X) (r s t : ℝ) :
    f.cycle.charge A s t r = f.charge A r s t := by
  unfold charge
  congr 1
  ext u
  simp [cycle]
  tauto

theorem price_rev (A : Prices.Atlas K X) (r s t : ℝ) :
    f.swap.charge A r t s = f.charge A r s t := by
  unfold charge
  congr 1
  ext u
  simp [swap]
  tauto
end Fan

def Boundary (K : Type) [Field K] :=
  ∀ {X : Type} [MetricSpace X] [CompleteSpace X] (M : Model K X)
    (f : Fan M.T) (a b c : ℝ), 0 < a → 0 < b → 0 < c →
    f.holds a b c → ¬ f.robust a b c → ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
      trial a b c r s t ≤ f.charge M.A r s t

end BOne.Circle
