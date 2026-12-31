import RP.SF167.TierRefund
import RP.SF167.TwoCrossings

/-! An edge class is marked only if the preselected user row matches.
The amounts are fixed before the subset of realized actions is known. -/
namespace R67.Net
noncomputable section
open Finset Submodule Contacts
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {a b : R → E} {m : R → ℚ}
    {lead : Finset V → Mask D}


def hitWord (g : Net V E D) (P F : Finset E) (s : E → Mask D)
    (lead : Finset V → Mask D) (e : E) : ℚ :=
  if s e = lead (g.owner P F e) then 1 else 0

def allowedShare (g : Net V E D) (P F : Finset E) (s : E → Mask D)
    (lead : Finset V → Mask D) (x y : E) :=
  4*Tier.rate (g.hitWord P F s lead x+g.hitWord P F s lead y)

structure TaggedPairs (g : Net V E D) (P F : Finset E) (s : E → Mask D)
    (Z : R → Stamp V) (T : Finset R) (a b : R → E) (m : R → ℚ)
    (lead : Finset V → Mask D) : Prop where
  left : ∀ j ∈ T, a j ∈ F ∧ g.jump (Z j).cut (a j) ≠ 0
  right : ∀ j ∈ T, b j ∈ F ∧ g.jump (Z j).cut (b j) ≠ 0
  distinct : ∀ j ∈ T, g.owner P F (a j) ≠ g.owner P F (b j)
  billed : ∀ j ∈ T, m j ≤ g.allowedShare P F s lead (a j) (b j)
  letter : ∀ j ∈ T, s (a j) + s (b j) = g.sig (Z j).cut

def classOrder (g : Net V E D) (F G : Finset E) (s : E → Mask D) (e : E) :=
  toLex (g.classPrice F G s e,g.data.codeE.word e)

def representative (F G : Finset E) (s : E → Mask D) (a : R → E) :=
  reprOf F (shortRow s G) ∘ a

namespace TaggedPairs
variable (c : g.TaggedPairs P F s Z T a b m lead)
include c

theorem mono (ht : U ⊆ T) : g.TaggedPairs P F s Z U a b m lead :=
  ⟨fun _ hj => c.left _ (ht hj),fun _ hj => c.right _ (ht hj),
    fun _ hj => c.distinct _ (ht hj),fun _ hj => c.billed _ (ht hj),
    fun _ hj => c.letter _ (ht hj)⟩

theorem cap (i) (hi : i ∈ T) : m i ≤ 4 := by
  apply (c.billed _ hi).trans
  unfold allowedShare
  exact mul_le_of_le_one_right (by norm_num) (Tier.rate_bounds _).2

theorem ordered (G : Finset E) :
    ∃ l h, g.TaggedPairs P F s Z T l h m lead ∧
      ∀ i ∈ T, g.classOrder F G s (representative F G s l i) ≤
        g.classOrder F G s (representative F G s h i) := by
  let test (i : R) := g.classOrder F G s (representative F G s a i) ≤
    g.classOrder F G s (representative F G s b i)
  let l (i : R) := if test i then a i else b i
  let h (i : R) := if test i then b i else a i
  refine ⟨l,h,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro j hj
    unfold l;split
    · exact c.left j hj
    exact c.right j hj
  · intro j hj
    unfold h;split
    · exact c.right j hj
    exact c.left j hj
  · intro j hj
    unfold l h;split
    · exact c.distinct j hj
    exact (c.distinct j hj).symm
  · intro j hj
    unfold l h;split
    · exact c.billed _ hj
    unfold allowedShare
    rw [add_comm]
    exact c.billed _ hj
  · intro j hj
    unfold l h;split
    · exact c.letter _ hj
    rw [add_comm]
    exact c.letter _ hj
  intro i _
  simp only [representative,Function.comp_apply,l,h]
  split
  · assumption
  exact le_of_not_ge (by assumption)
end TaggedPairs
end
end R67.Net
