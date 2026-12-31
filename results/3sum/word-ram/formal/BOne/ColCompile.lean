import Word3.ColumnTour
import BOne.ShapeCompat

/- Adapted from Word3/ColumnCompile.lean, W1. B1 parameter and address specialization. -/

set_option autoImplicit false
namespace BOne.Bins
open Word3
open Word3.Columns hiding pick fast_left fast_right
open Word3.Ram Word3.Zero Word3.Zero.Low

variable {X : Type} {C : Context X} {I : X → Instance}
    {d t : X → ℕ} {a : X → ℤ} {κ g K : ℕ}

def pick (κ K n : ℕ) (t : Fin (schedule (BOne.Dims.internal κ n+1) K).length) :=
  entry (BOne.Dims.internal κ n) K t

theorem fast_left (r : Raw C I κ g) (ha : Fast C a)
    (hs : ∀ x, (a x).natAbs ≤ C.n x ^ κ)
    (hc : Fast C (fun x => Cell.channel (I x).A (a x)))
    (hw : Fast C (fun x => Grouped.mass (I x).A (I x).f (a x)))
    (ht : NatFast C t) (hi : ∀ x, t x < (schedule (BOne.Dims.internal κ (C.n x)+1) K).length) :
    Fast C (fun x => left (I x) (BOne.Dims.base κ) (C.n x ^ κ)
      (pick κ K (C.n x) ⟨t x,hi x⟩) (a x)) := by
  have hv := shifted_fast ha (r.size.pow κ) hs
  have hweights : ∀ k, Fast C (fun x => weight (I x).A (I x).f k (a x)) := by
    rintro (_|_|_)
    · exact Fast.const C 1
    · exact hc
    · exact hw
  exact item_fast (w := fun x k => weight (I x).A (I x).f k (a x)) (callable_x C)
    (Nat.zero_lt_of_lt (BOne.Dims.base_ge κ)) r.insideBOne hv ht hweights hi

theorem fast_right (r : Raw C I κ g) (ha : Fast C a)
    (hs : ∀ x, (a x).natAbs ≤ C.n x ^ κ)
    (hc : Fast C (fun x => Cell.channel (I x).B (a x)))
    (hw : Fast C (fun x => Grouped.mass (I x).B (I x).g (a x)))
    (ht : NatFast C t) (hi : ∀ x, t x < (schedule (BOne.Dims.internal κ (C.n x)+1) K).length) :
    Fast C (fun x => right (I x) (BOne.Dims.base κ) (C.n x ^ κ)
      (pick κ K (C.n x) ⟨t x,hi x⟩) (a x)) := by
  have hv := shifted_fast ha (r.size.pow κ) hs
  have hweights : ∀ k, Fast C (fun x => weight (I x).B (I x).g k (a x)) := by
    rintro (_|_|_)
    · exact Fast.const C 1
    · exact hc
    · exact hw
  exact item_fast (w := fun x k => weight (I x).B (I x).g k (a x)) (callable_y C)
    (Nat.zero_lt_of_lt (BOne.Dims.base_ge κ)) r.insideBOne hv ht hweights hi

end BOne.Bins
