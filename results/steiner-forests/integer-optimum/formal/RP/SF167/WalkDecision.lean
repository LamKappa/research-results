import RP.SF167.Physical
import RP.SF167.Codec

/-! Graph tests by explicit closure over the input edge IDs. -/
namespace R67.Net
open Finset
variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {P : Finset E} {S : Finset V} {g : Net V E D} {x y : V}

def stepSet (g : Net V E D) (P : Finset E) (S : Finset V) :=
  S ∪ P.biUnion fun i =>
    if (g.ends i).1 ∈ S ∨ (g.ends i).2 ∈ S
    then {(g.ends i).1,(g.ends i).2} else ∅

def findSet (g : Net V E D) (P : Finset E) (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 => g.stepSet P (g.findSet P x n)

omit [DecidableEq E] in
theorem sub_step (g : Net V E D) (P : Finset E) (S : Finset V) :
    S ⊆ g.stepSet P S := subset_union_left

omit [DecidableEq E] in
theorem base_in (g : Net V E D) (P : Finset E) (x : V) (n : ℕ) :
    x ∈ g.findSet P x n := by
  induction n with
  | zero => exact mem_singleton_self _
  | succ n ih => exact g.sub_step P _ ih

theorem in_reachable {n : ℕ} (h : y ∈ g.findSet P x n) : g.walk P x y := by
  induction n generalizing y with
  | zero =>
    obtain rfl := mem_singleton.mp h
    exact .refl
  | succ n ih =>
    rcases mem_union.mp h with h|h
    · exact ih h
    obtain ⟨e,he,h⟩ := mem_biUnion.mp h
    split at h
    next hs =>
      rcases mem_insert.mp h with rfl|h'
      · rcases hs with h1|h1
        · exact ih h1
        exact .snoc (ih h1) ⟨e,by simp [paid,he],Or.inr rfl⟩
      obtain rfl := mem_singleton.mp h'
      rcases hs with h1|h1
      · exact .snoc (ih h1) ⟨e,by simp [paid,he],Or.inl rfl⟩
      exact ih h1
    next => contradiction

omit [DecidableEq E] in
theorem stable_set (g : Net V E D) (P : Finset E) (x : V) (n : ℕ) :
    g.stepSet P (g.findSet P x n) = g.findSet P x n ∨
    n < (g.findSet P x n).card := by
  induction n with
  | zero => right;simp [findSet]
  | succ n ih =>
    by_cases he : g.stepSet P (g.findSet P x n) = g.findSet P x n
    · left;rw [findSet,he];exact he
    have hs := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨g.sub_step P (g.findSet P x n),Ne.symm he⟩)
    exact .inr (lt_of_le_of_lt (ih.resolve_left he) hs)

variable [Fintype V]

theorem reach_iff : y ∈ g.findSet P x (Fintype.card V) ↔ g.walk P x y := by
  refine ⟨in_reachable,?_⟩
  let S := g.findSet P x (Fintype.card V)
  have he : g.stepSet P S=S :=
    (g.stable_set P x _).resolve_right (not_lt_of_ge (card_le_univ _))
  have hs (i) (hi : i ∈ P) (h0 : (g.ends i).1 ∈ S ∨ (g.ends i).2 ∈ S) :
      (g.ends i).1 ∈ S ∧ (g.ends i).2 ∈ S := by
    have ht : {(g.ends i).1,(g.ends i).2} ⊆ g.stepSet P S := by
      intro v hv
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,by rw [ite_eq_left h0];exact hv⟩)
    rw [he] at ht
    exact ⟨ht (by simp),ht (by simp)⟩
  intro h
  unfold walk at h
  induction h with
  | refl => exact g.base_in _ _ _
  | @snoc a b _ hstep ih =>
    obtain ⟨e,hp,h'⟩ := hstep
    have hi : e ∈ P := by simpa [paid] using hp
    change g.ends e=(a,b) ∨ g.ends e=(b,a) at h'
    have hh := hs e hi
    rcases h' with h1|h1
    · simp only [h1] at hh
      exact (hh (.inl ih)).2
    simp only [h1] at hh
    exact (hh (.inr ih)).1


end R67.Net
namespace R67.Net
variable {V E D : Type} [DecidableEq E]

instance decWalk (g : Net V E D) (P : Finset E) (x y : V) :
    Decidable (g.walk P x y) := by
  letI := g.data.vertices
  letI := g.data.idV
  let b : Net V E D := {g with cost := fun _ => 0, nn := fun _ => le_rfl}
  exact decidable_of_iff (y ∈ b.findSet P x (Fintype.card V)) (reach_iff (g:=b))

instance decServes (g : Net V E D) (P : Finset E) : Decidable (g.serves P) := by
  letI := g.data.names
  unfold serves
  infer_instance

instance decComplete (g : Net V E D) (P Q : Finset E) : Decidable (g.completes P Q) := by
  unfold completes;infer_instance

instance decPossible [Fintype E] (g : Net V E D) : Decidable g.possible := by
  unfold possible;infer_instance
end R67.Net
