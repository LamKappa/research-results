import BOne.Readback

/-!
Only one tag on each encoded point is retained. The action may have
stabilizers and the decoder may have many preimages.
-/
noncomputable section
set_option autoImplicit false
namespace BOne
open Shell BOne.Flag Finset
open scoped Classical

structure Encoding (P W O G : Type) [AddCommGroup G] where
  put : P → W
  get : W → P
  left : Function.LeftInverse get put
  orbit : P → O
  label : P → G
  rep : O → W
  move : G → W → W
  shift : ∀ d e w, move d (move e w) = move (d + e) w
  place : ∀ p, move (label p) (rep (orbit p)) = put p

namespace Encoding
variable {P W O G : Type} [AddCommGroup G] (E : Encoding P W O G)

def names : Names P O G where
  orbit := E.orbit
  tag := E.label
  separate := by
    intro p q h h'
    apply E.left.injective
    rw [← E.place p,← E.place q,h,h']

def supplier (d : G) (p : P) : P := E.get (E.move d (E.put p))
def accept (d : G) (p : P) : Prop :=
  let q := E.supplier d p
  E.put q = E.move d (E.put p) ∧ E.orbit q = E.orbit p ∧ E.label q = d + E.label p

theorem selected {d : G} {p q : P} :
    (E.orbit q = E.orbit p ∧ E.label q - E.label p = d) ↔
      E.accept d p ∧ E.supplier d p = q := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have hs : E.put q = E.move d (E.put p) := by
      rw [← E.place p, E.shift, ← sub_eq_iff_eq_add.mp h₂, ← h₁,E.place q]
    have ht : E.supplier d p = q := by rw [supplier,← hs,E.left q]
    refine ⟨?_,ht⟩
    unfold accept
    rw [ht]
    exact ⟨hs,h₁,sub_eq_iff_eq_add.mp h₂⟩
  · rintro ⟨h,rfl⟩
    exact ⟨h.2.1,sub_eq_iff_eq_add.mpr h.2.2⟩

theorem different {d : G} {p : P} (hd : d ≠ 0) (h : E.accept d p) :
    E.supplier d p ≠ p := by
  intro he
  have e := h.2.2
  rw [he] at e
  exact hd ((sub_eq_iff_eq_add.mpr e).symm.trans (sub_self _))

end Encoding

namespace Encoding
variable {P W O V K : Type} [Fintype P] [Field K] [AddCommGroup V] [Module K V]
  [Fintype V] {J s b : ℕ}
  (E : Encoding P W O (Fin s → Grid V J)) (g : Change K V J)

def correction (b : ℕ) (v : P → ℤ) (p : P) :=
  ∑ d ∈ (depth g).live b s,
    if E.accept d p then Names.gain g b d * v (E.supplier d p) else 0

theorem correction_eq (b : ℕ) (v : P → ℤ) (p : P) :
    E.names.adjust g b v p = E.correction g b v p := by
  refine sum_congr rfl fun d _ => ?_
  have e (q : P) : E.names.hit d p q ↔ E.accept d p ∧ E.supplier d p = q :=
    E.selected
  by_cases h : E.accept d p
  · simp only [e,h,true_and,ite_true,Fintype.sum_ite_eq]
  · simp [e,h]

theorem recovered (hb : 0 < b) (v : P → ℤ) (p : P) :
    E.names.folded g b v p - E.correction g b v p = v p := by
  rw [← correction_eq]
  exact E.names.recover g hb v p

end Encoding
end BOne
