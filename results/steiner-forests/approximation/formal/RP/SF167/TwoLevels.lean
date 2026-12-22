import RP.SF167.PriceDrift
/-! Product weights for lists of unequal lengths. The enumeration of slots
is immaterial to the averaged answer. -/
namespace R67.Pricing
open Finset
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P : Finset E} {h : History E}

structure Levels (g : Net V E D) (P : Finset E) (h : History E) where
  outer : ℕ
  pos : 0 < outer
  inner : Fin outer → ℕ
  full : ∀ j, 0 < inner j
  offer : ∀ j, Fin (inner j) → Display g P h

namespace Levels
variable (B : Levels g P h)
abbrev Idx := Σ j, Fin (B.inner j)
abbrev count := Fintype.card B.Idx
def slot : Fin B.count ≃ B.Idx := (Fintype.equivFin B.Idx).symm
def weight (x : B.Idx) : ℚ := 1 / (B.inner x.1 : ℚ) / B.outer

theorem sum_eq (w : B.Idx → ℚ) :
    ∑ i : Fin B.count, B.weight (B.slot i)*w (B.slot i) =
    (∑ j, (∑ t, w ⟨j,t⟩) / B.inner j) / B.outer := by
  rw [Equiv.sum_comp B.slot (fun x => B.weight x*w x), Fintype.sum_sigma]
  simp only [weight, div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  ring

def panel : Panel g P h where
  size := B.count
  menu i := B.offer (B.slot i).1 (B.slot i).2
  mass i := B.weight (B.slot i)
  positive i := by unfold weight; positivity
  total := by
    have h₁ (j : Fin B.outer) : (∑ _ : Fin (B.inner j), (1 : ℚ)) / B.inner j = 1 := by
      simp [Nat.ne_of_gt (B.full j)]
    have h₂ := B.sum_eq (fun _ => 1)
    simp only [mul_one,h₁] at h₂
    simpa [Nat.ne_of_gt B.pos] using h₂

theorem mean_eq (w : B.Idx → ℚ) :
    B.panel.mean (fun t => w (B.slot t)) =
    (∑ j, (∑ t, w ⟨j,t⟩) / B.inner j) / B.outer := B.sum_eq w

end Levels
end
end R67.Pricing
