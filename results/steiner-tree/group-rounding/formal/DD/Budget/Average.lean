import DD.Association
import DD.Group
/-! Linear pricing commutes with a finite law, even when the elements
of the sampled set are highly correlated. -/
namespace DD.Budget
noncomputable section
open Finset Clock

namespace Lin
variable {T : Type} (L : (T → ℝ) →ₗ[ℝ] ℝ)
theorem add (a b : T → ℝ) :
    L (fun t => a t+b t) = L a + L b := map_add L a b
theorem sub (a b : T → ℝ) :
    L (fun t => a t-b t) = L a - L b := map_sub L a b
theorem mul (a : ℝ) (f : T → ℝ) :
    L (fun t => a*f t) = a*L f := map_smul L a f
theorem times (f : T → ℝ) (a : ℝ) :
    L (fun t => f t*a) = L f * a := by
  simp only [mul_comm _ a]
  exact mul L a f

theorem sum {A : Type} (J : Finset A) (f : A → T → ℝ) :
    L (fun t => ∑ j ∈ J, f j t) = ∑ j ∈ J, L (f j) := by
  have e : (fun t => ∑ j ∈ J, f j t) = ∑ j ∈ J, f j := by
    funext t;rw [Finset.sum_apply]
  rw [e,map_sum]

theorem cross {A I : Type} [DecidableEq A]
    (J : Finset I) (G : I → Finset A) (x : I → ℝ) (s : ℝ)
    (U : Finset A) (f : T → Finset A → ℝ) :
    L (fun t => avg J G x s U (f t)) = avg J G x s U (fun A => L (fun t => f t A)) := by
  unfold avg
  rw [sum L U.powerset (fun B t => coeff (f t) B * decay (mu J G x B) s)]
  refine sum_congr rfl fun B _ => ?_
  rw [times]
  unfold coeff
  simp only [Lin.sum,Lin.mul]
end Lin

structure World (V I : Type) [DecidableEq V] where
  J : Finset I
  G : I → Finset V
  x : I → ℝ
  U : Finset V
  rates : Twig.Rates J G x U

namespace World
variable {V I : Type} [DecidableEq V] (a : World V I)
def mean (t : ℝ) : (Finset V → ℝ) →ₗ[ℝ] ℝ where
  toFun := avg a.J a.G a.x t a.U
  map_add' := fun _ _ => avg_add
  map_smul' := fun r _ => avg_scale r

def μ (B : Finset V) := mu a.J a.G a.x B
def σ (B : Finset V) := sigma a.J a.G a.x B

theorem const (t b : ℝ) : a.mean t (fun _ => b) = b := avg_const _
theorem cut {t : ℝ} {f g : Finset V → ℝ} (e : ∀ S ⊆ a.U, f S = g S) :
    a.mean t f = a.mean t g := avg_congr e

theorem lower {t : ℝ} (ht : 0 ≤ t) {f g : Finset V → ℝ} (c : ∀ S ⊆ a.U, f S ≤ g S) :
    a.mean t f ≤ a.mean t g := avg_mono a.rates.nonneg ht c
theorem nn {t : ℝ} (ht : 0 ≤ t) {f : Finset V → ℝ} (c : ∀ S ⊆ a.U, 0 ≤ f S) :
    0 ≤ a.mean t f := avg_nonneg a.rates.nonneg ht c

theorem miss (t : ℝ) {B : Finset V} (sub : B ⊆ a.U) :
    a.mean t (unmarked B) = decay (a.μ B) t := by
  change avg _ _ _ _ _ _ = _
  rw [survival,ite_eq_left sub];rfl

theorem comm {T : Type} (L : (T → ℝ) →ₗ[ℝ] ℝ) (t : ℝ)
    (f : T → Finset V → ℝ) :
    L (fun u => a.mean t (f u)) = a.mean t (fun S => L (fun u => f u S)) :=
  Lin.cross L a.J a.G a.x t a.U f

end World
end
end DD.Budget
