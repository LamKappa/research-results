import DD.Budget.Average
import DD.Budget.Width
import DD.Budget.Dawn
/-! Only interchange linear maps across a finite set of masks. -/
namespace DD.Budget
open Finset
noncomputable section

variable {M T : Type}
def Depends (S : Finset M) (L : (M → ℝ) →ₗ[ℝ] ℝ) :=
  ∀ f g, (∀ a ∈ S, f a = g a) → L f = L g

theorem Depends.represent [DecidableEq M] {S : Finset M} {L : (M → ℝ) →ₗ[ℝ] ℝ}
    (h : Depends S L) (f : M → ℝ) :
    L f = ∑ i ∈ S, (f i)*L (fun j => if i=j then 1 else 0) := by
  have g : L f = L (fun j => ∑ i ∈ S, f i * (if i=j then 1 else 0)) := by
    apply h
    intro i hi
    simp [mul_ite,hi]
  rw [g,Lin.sum L S (fun i j => f i * (if i=j then 1 else 0))]
  exact sum_congr rfl fun _ _ => Lin.mul .. 

theorem Depends.swap {S : Finset M} {L : (M → ℝ) →ₗ[ℝ] ℝ}
    (h : Depends S L) (W : (T → ℝ) →ₗ[ℝ] ℝ) (f : T → M → ℝ) :
    W (fun t => L (f t)) = L (fun m => W (fun t => f t m)) := by
  classical
  rw [show (fun t => L (f t)) = _ from funext fun t => h.represent (f t),
      h.represent (fun m => W (fun t => f t m))]
  rw [Lin.sum W S (fun i t => f t i * L (fun j => if i = j then 1 else 0))]
  exact sum_congr rfl fun _ _ => Lin.times .. 

def Functional (L : (M → ℝ) →ₗ[ℝ] ℝ) (a : M → ℝ) : (M → ℝ) →ₗ[ℝ] ℝ where
  toFun f := L (fun i => a i * f i)
  map_add' f g := by simp only [Pi.add_apply,mul_add,Lin.add]
  map_smul' r f := by
    change L (fun i => a i * (r * f i)) = r * L (fun i => a i * f i)
    rw [← Lin.mul];congr 1;funext;ring

def timed (w : ℝ → ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ := Functional early w

theorem timed_apply (w f : ℝ → ℝ) : timed w f = early (fun t => w t*f t) := rfl

namespace World
variable {V ι : Type} [DecidableEq V] (a : World V ι)
theorem finite_law (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) : Depends a.U.powerset (a.total L) :=
  fun _ _ h => a.total_ext _ (fun S sub => h S (mem_powerset.mpr sub))
end World
end
end DD.Budget
