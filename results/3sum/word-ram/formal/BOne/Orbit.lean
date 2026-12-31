import BOne.Physical
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Choose the representative and one displacement on a fixed finite
word set. The orbit bound counts fixed words, not just fixed points of
the decoding. The latter would be false in the presence of aliases. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne.Orbit
open Finset

variable {P W G : Type} [AddCommGroup G] [AddAction G W]

abbrev Classes (G W : Type) [AddCommGroup G] [AddAction G W] :=
  AddAction.orbitRel.Quotient G W

def index (G : Type) [AddCommGroup G] [AddAction G W] (w : W) : Classes G W :=
  Quotient.mk (AddAction.orbitRel G W) w

theorem displacement (G : Type) [AddCommGroup G] [AddAction G W] (w : W) :
    ∃ d : G, d +ᵥ (index G w).out = w := by
  have h : index G w = Quotient.mk (AddAction.orbitRel G W) (index G w).out :=
    (Quotient.out_eq _).symm
  exact Quotient.exact h

def select (G : Type) [AddCommGroup G] [AddAction G W] (get : W → P) (put : P → W)
    (inverse : Function.LeftInverse get put) : Encoding P W (Classes G W) G where
  put := put
  get := get
  left := inverse
  orbit p := index G (put p)
  label p := (displacement G (put p)).choose
  rep c := c.out
  move d w := d +ᵥ w
  shift d e w := (add_vadd d e w).symm
  place p := (displacement G (put p)).choose_spec

variable [Fintype W] [Fintype G]

/-- The full group, including the zero displacement, is used for this bound. -/
theorem count [Fintype (Classes G W)] {Z : G → Type} [∀ d, Fintype (Z d)]
    (see : ∀ d, W → Z d)
    (inj : ∀ d x y, d +ᵥ x = x → d +ᵥ y = y → see d x = see d y → x = y) :
    Fintype.card (Classes G W) * Fintype.card G ≤ ∑ d, Fintype.card (Z d) := by
  rw [← AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup]
  refine sum_le_sum fun d _ => ?_
  exact Fintype.card_le_of_injective (fun x : AddAction.fixedBy W d => see d x.1)
    (fun x y h => Subtype.ext (inj d x.1 y.1 x.property y.property h))

variable {P' W' O O' G' : Type} [AddCommGroup G']

/-- The local choices are made only once. Repeated coordinates use
their products, and need no search for a representative at run time. -/
def power (E : Encoding P' W' O' G') (s : ℕ) :
    Encoding (Fin s → P') (Fin s → W') (Fin s → O') (Fin s → G') where
  put p k := E.put (p k)
  get w k := E.get (w k)
  left p := funext fun k => E.left (p k)
  orbit p k := E.orbit (p k)
  label p k := E.label (p k)
  rep o k := E.rep (o k)
  move d w k := E.move (d k) (w k)
  shift d e w := funext fun k => E.shift (d k) (e k) (w k)
  place p := funext fun k => E.place (p k)

end BOne.Orbit
