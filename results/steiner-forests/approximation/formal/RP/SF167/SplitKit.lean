import RP.SF167.Constants
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Tauto

/-! Finite cuts of an old tree, oriented away from its largest prize.
All separation and incidence tests use physical endpoint sets. -/
namespace R67.Split
noncomputable section
open Finset
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]

def Nested (s : I → Finset V) (E : Finset I) :=
  ∀ i ∈ E, ∀ j ∈ E, s i ⊆ s j ∨ s j ⊆ s i ∨ Disjoint (s i) (s j)

def Same (s : I → Finset V) (E : Finset I) (a b : V) :=
  ∀ i ∈ E, a ∈ s i ↔ b ∈ s i

def Apart (s : I → Finset V) (E : Finset I) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, Same s E x y → x=y

def Untouched (s : I → Finset V) (E : Finset I) (S B : Finset V) :=
  Apart s E B ∧ ∀ x ∈ B, ∀ y ∈ S, ¬ Same s E x y

def UniquePair (s : I → Finset V) (E : Finset I) (i : I) (x y : V) :=
  x ∈ s i ∧ y ∉ s i ∧ Same s (E.erase i) x y

variable {s : I → Finset V} {E R T : Finset I} {S A B : Finset V} {x y u v : V} {i : I}
omit [DecidableEq V] [DecidableEq I] in
theorem Nested.sub (h : Nested s E) (hs : R ⊆ E) : Nested s R :=
  fun _ hi _ hj => h _ (hs hi) _ (hs hj)

omit [DecidableEq V] [DecidableEq I] in
theorem Same.refl (s : I → Finset V) (E : Finset I) (x : V) : Same s E x x :=
  fun _ _ => Iff.rfl
omit [DecidableEq V] [DecidableEq I] in
theorem Same.symm (h : Same s E x y) : Same s E y x := fun _ hi => (h _ hi).symm
omit [DecidableEq V] [DecidableEq I] in
theorem Same.trans (h : Same s E x y) (h' : Same s E y v) : Same s E x v :=
  fun _ hi => (h _ hi).trans (h' _ hi)
omit [DecidableEq V] [DecidableEq I] in
theorem Same.sub (h : Same s E x y) (hs : R ⊆ E) : Same s R x y :=
  fun _ hi => h _ (hs hi)

omit [DecidableEq V] in
theorem Same.insert (h : Same s E x y) (hi : x ∈ s i ↔ y ∈ s i) :
    Same s (insert i E) x y := by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact hi
  · exact h _ hj

omit [DecidableEq V] [DecidableEq I] in
theorem Apart.sub (ha : Apart s E A) (hb : B ⊆ A) : Apart s E B :=
  fun _ hx _ hy => ha _ (hb hx) _ (hb hy)
omit [DecidableEq V] [DecidableEq I] in
theorem Apart.more (ha : Apart s R A) (hr : R ⊆ E) : Apart s E A :=
  fun _ hx _ hy h => ha _ hx _ hy (h.sub hr)

omit [DecidableEq I] in
theorem Apart.union (hs : Apart s R S) (hb : Untouched s R S B) :
    Apart s R (S ∪ B) ∧ Disjoint S B := by
  have hd : Disjoint S B := disjoint_left.mpr fun _ h k => hb.2 _ k _ h (.refl _ _ _)
  refine ⟨?_,hd⟩
  intro x hx y hy he
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
  · exact hs _ h _ k he
  · exact False.elim (hb.2 _ k _ h he.symm)
  · exact False.elim (hb.2 _ h _ k he)
  · exact hb.1 _ h _ k he

omit [DecidableEq V] [DecidableEq I] in
/-- A cut splitting one current block cannot split another. -/
theorem same_block (hn : Nested s E) (hr : R ⊆ E) (hi : i ∈ E)
    (hxy : Same s R x y) (huv : Same s R u v)
    (hne : ¬(x ∈ s i ↔ y ∈ s i)) (hne' : ¬(u ∈ s i ↔ v ∈ s i)) :
    Same s R x u := by
  intro j hj
  have ha := hxy j hj
  have hb := huv j hj
  rcases hn _ hi _ (hr hj) with h|h|h
  · have hx : x ∈ s j := by
      by_contra h0
      exact hne ⟨fun hx => (h0 (h hx)).elim,fun hy => (h0 (ha.mpr (h hy))).elim⟩
    have hu : u ∈ s j := by
      by_contra h0
      exact hne' ⟨fun hu => (h0 (h hu)).elim,fun hv => (h0 (hb.mpr (h hv))).elim⟩
    exact iff_of_true hx hu
  · exact iff_of_false
      (fun hx => hne (iff_of_true (h hx) (h (ha.mp hx))))
      (fun hu => hne' (iff_of_true (h hu) (h (hb.mp hu))))
  · exact iff_of_false
      (fun hx => hne (iff_of_false (disjoint_right.mp h hx) (disjoint_right.mp h (ha.mp hx))))
      (fun hu => hne' (iff_of_false (disjoint_right.mp h hu) (disjoint_right.mp h (hb.mp hu))))

end
end R67.Split
