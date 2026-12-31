import BOne.DigitSplit

/-! The layer bound survives the physical change of coordinates.
The all-target value is still indexed by a left high cell on the W1
side. The map chooses the complementary right high cell in B1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open scoped Classical
namespace BOne.Size
open Seven Word3 Word3.Rank Word3.Labels Word3.Grouped Word3.Carry Word3.Cell
variable {p m s q n κ w d k B : ℕ} [Fact p.Prime] {x : Instance}

def selected (p m s k n B κ : ℕ) [Fact p.Prime] (x : Instance) (c : Pattern d) :=
  selectedTags p x B (n^κ) k (high m s) (middle m s) (rest m s) (empty p d) c

abbrev Bank (p m s : ℕ) :=
  Buckets.Input (GridHigh p m s) (GridSite p m s) (GridFront p m s) (GridTail p m s)

def leftBank (x : Instance) (D : Tags (LH p m s) (LL p m s)) : Bank p m s :=
  (adapter p m s).box (singles (keys x.A) D.left) D.left

def rightBank (x : Instance) (D : Tags (LH p m s) (LL p m s)) : Bank p m s :=
  (adapter p m s).box (singles (keys x.B) D.right) D.right

def targetBank (x : Instance) (D : Tags (LH p m s) (LL p m s)) : Bank p m s :=
  (adapter p m s).box (keys x.C) D.target

namespace Input
variable (h : Input x p m s q n k B κ d w)
include h

theorem limits (c : Pattern d) :
    let T := selected p m s k n B κ x c
    (leftBank x T).bounded (p^k) ∧ (rightBank x T).bounded (p^k) ∧
      (targetBank x T).bounded (p^k) := by
  intro T
  let D := signedData p x B (n^κ) c
  let R := D.middle k (high m s) (middle m s)
  let F := adapter p m s
  let M := mapPosition p m s
  have h₁ : (leftBank x T).bounded (p^k) :=
    F.transfer T.left (Finset.filter_subset _ _) (R.full ∘ D.x) M M.injective
      (fun v => complete_axis D m s k c (D.x v)) (fun t => (h.buckets c t).1)
  have h₂ : (rightBank x T).bounded (p^k) :=
    F.transfer T.right (Finset.filter_subset _ _) (R.full ∘ D.y) M M.injective
      (fun v => complete_axis D m s k c (D.y v)) (fun t => (h.buckets c t).2.1)
  have h₃ : (targetBank x T).bounded (p^k) :=
    F.transfer T.target (Finset.Subset.refl _) (R.full ∘ D.z) M M.injective
      (fun v => complete_axis D m s k c (D.z v)) (fun t => (h.buckets c t).2.2)
  exact ⟨h₁,h₂,h₃⟩

theorem target_layer (c : Pattern d) (j : Fin x.c) :
    (targetBank x (selected p m s k n B κ x c)).index (x.C j) < p^k :=
  (h.limits c).2.2.lt (key_mem x.C j)

theorem read (c : Pattern d) (j : Fin x.c) (a : LH p m s) (f g : ℤ → ℤ) :
    let D := selected p m s k n B κ x c
    (adapter p m s).lookup x D (p^k) (x.C j) a f g =
      Word3.Zero.bilinear (live x D (x.C j) a) f g :=
  (adapter p m s).live_lookup x _ (h.limits c).1 (h.limits c).2.1 j a f g

end Input
end BOne.Size
