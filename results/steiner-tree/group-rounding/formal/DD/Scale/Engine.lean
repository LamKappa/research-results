import DD.Scale.Walk

/-! A bounded-ratio instance can be bought without knowing the
comparison. The root is charged as a terminal even if the supplied
list repeats or omits it. -/
namespace DD.Scale
open KSum Physical Finset
noncomputable section

abbrev Engine (V E : Type) :=
  Network V E → (E → ℚ) → List V → List E → List V → V → Finset E

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def Good (buy : Engine V E) (ρ : ℕ) (d : ℝ) : Prop :=
  ∀ (G : Network V E) (w : E → ℚ) (vs : List V) (es : List E) (S : List V) (r : V)
    (a : ℝ), (∀ i, i ∈ vs) → (∀ i, i ∈ es) → (∀ i, 0 ≤ w i) → 0 < a →
    (∀ x, ∃ P, Reach G P r x ∧ bill (fee w) P ≤ ρ*a) →
    (∀ x ∈ insert r S.toFinset, ∀ y ∈ insert r S.toFinset, ∀ P, Reach G P x y →
      bill (fee w) P < a → x = y) →
    ∀ Q, spans G Q (insert r S.toFinset) →
      let P := buy G w vs es S r
      spans G P (insert r S.toFinset) ∧ bill (fee w) P ≤ d * bill (fee w) Q

variable (buy : Engine V E)
def filtered (S : List V) (r : V) := S.filter fun x => decide (x ≠ r)
def choose (G : Network V E) (w : E → ℚ) (vs : List V) (es : List E)
    (S : List V) (r : V) :=
  if (filtered S r).isEmpty then ∅ else buy G w vs es (filtered S r) r

omit [DecidableEq E] in
theorem remaining (S : List V) (r : V) :
    insert r (filtered S r).toFinset = insert r S.toFinset ∧ r ∉ (filtered S r).toFinset := by
  refine ⟨?_,by simp [filtered]⟩
  ext x;by_cases e : x = r <;> simp [filtered,e]

omit [DecidableEq V] in
theorem alone (G : Network V E) (r : V) : spans G ∅ {r} := by
  intro i a j b
  rw [mem_singleton.mp a,mem_singleton.mp b]

end
end DD.Scale
