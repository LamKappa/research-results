import RP.SF167.Fan
namespace R67.Clusters
noncomputable section
open Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {A S L B : Finset X} {x y z : X} {K : ℕ} {R : X → X → Prop}

namespace Fan
variable {a : Fan S}

inductive Down (a : Fan S) (A : Finset X) (x : X) : X → Prop where
  | root (hx : x ∈ A) : Down a A x x
  | follow {z y : X} : Down a A x z → y ∈ A → z ∈ a.later y → Down a A x y

omit [DecidableEq X] in
theorem Down.src (h : Down a A x y) : x ∈ A := by
  induction h with
  | root h => exact h
  | follow _ _ _ ih => exact ih

omit [DecidableEq X] in
theorem Down.dst (h : Down a A x y) : y ∈ A := by
  cases h with
  | root h => exact h
  | follow _ h _ => exact h

omit [DecidableEq X] in
theorem Down.trans (h : Down a A x y) (h' : Down a A y z) : Down a A x z := by
  induction h' with
  | root => exact h
  | follow _ hy he ih => exact ih.follow hy he

omit [DecidableEq X] in
theorem Down.mono (h : Down a A x y) (hl : A ⊆ B) : Down a B x y := by
  induction h with
  | root hx => exact .root (hl hx)
  | follow _ hy he ih => exact ih.follow (hl hy) he

omit [DecidableEq X] in
theorem Down.order (h : Down a A x y) (hl : A ⊆ S) : a.time y ≤ a.time x := by
  induction h with
  | root => exact le_rfl
  | follow _ hy he ih => exact (a.inc (hl hy) he).le.trans ih

theorem Down.neighbor (h : Down a A x y) (hl : A ⊆ S) (hz : z ∈ A)
    (he : z ∈ a.later y) : Down a A x z ∨ z ∈ a.later x := by
  induction h with
  | root => exact .inr he
  | @follow u v hu hv hd ih =>
    by_cases e : u=z
    · subst z; exact .inl hu
    rcases a.side (hl hv) hd he e with h|h
    · exact ih h
    exact .inl (hu.follow hz h)

def cone (a : Fan S) (A : Finset X) (x : X) := A.filter (Down a A x)
def above (a : Fan S) (A : Finset X) (y : X) := A.filter fun x => Down a A x y
omit [DecidableEq X] in
theorem in_cone : y ∈ a.cone A x ↔ Down a A x y :=
  mem_filter.trans ⟨And.right,fun h => ⟨h.dst,h⟩⟩
omit [DecidableEq X] in
theorem in_above : x ∈ a.above A y ↔ Down a A x y :=
  mem_filter.trans ⟨And.right,fun h => ⟨h.src,h⟩⟩
omit [DecidableEq X] in
theorem subcone (a : Fan S) (A : Finset X) (x : X) : a.cone A x ⊆ A := filter_subset ..
omit [DecidableEq X] in
theorem cones_mono (a : Fan S) (x : X) (hl : A ⊆ B) : a.cone A x ⊆ a.cone B x :=
  fun _ h => in_cone.mpr ((in_cone.mp h).mono hl)

theorem branches (a : Fan S) (h : A ⊆ S) :
    ∃ f : X → X, (∀ x ∈ A,Down a A (f x) x) ∧
       ∀ x ∈ A,∀ y ∈ A,y ∈ a.later x → f x=f y := by
  have hc (x : X) : ∃ z : X, x ∈ A →
      Down a A z x ∧ ∀ w : X,Down a A w x → a.time w ≤ a.time z := by
    by_cases hx : x ∈ A
    · obtain ⟨z,hz,hm⟩ := exists_max_image _ a.time
        (show (a.above A x).Nonempty from ⟨x,in_above.mpr (.root hx)⟩)
      exact ⟨z,fun _ => ⟨in_above.mp hz,fun _ hw => hm _ (in_above.mpr hw)⟩⟩
    exact ⟨x,fun hh => (hx hh).elim⟩
  choose f hf using hc
  refine ⟨f,fun x hx => (hf x hx).1,?_⟩
  intro x hx y hy he
  obtain ⟨hx₁,hx₂⟩ := hf x hx
  obtain ⟨hy₁,hy₂⟩ := hf y hy
  have h₁ := hx₂ _ (hy₁.follow hx he)
  apply a.uniq (h hx₁.src) (h hy₁.src)
  rcases hx₁.neighbor h hy he with h'|h'
  · exact le_antisymm (hy₂ _ h') h₁
  have h₂ := a.inc (h hx₁.src) h'
  exact False.elim ((hx₂ y ((Down.root hy).follow hx he)).not_gt h₂)

end Fan
end
end R67.Clusters
