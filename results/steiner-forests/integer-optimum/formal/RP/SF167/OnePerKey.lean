import RP.SF167.StablePrices
import RP.SF167.Codec
namespace R67.Split
noncomputable section
open Finset
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E T M R D : Finset I} {A B S Y : Finset V} {r x y : V} {i : I}
    {p d : V → ℚ} {w : I → ℚ} {t : ℚ} {n : ℕ}
namespace Calc

/-- The list order is part of the finite choice. Start with all old winners. -/
def greedy {X K : Type} [DecidableEq X] [DecidableEq K] (key : X → K) :
    List X → Finset X → Finset X
  | [],B => B
  | x::l,B =>
    let Y := greedy key l B
    if key x ∈ Y.image key then Y else insert x Y

theorem greedy_ok {X K : Type} [DecidableEq X] [DecidableEq K]
    (key : X → K) (l : List X) {B : Finset X} (hb : Set.InjOn key B) :
    let Y := greedy key l B
    Y ⊆ l.toFinset ∪ B ∧ B ⊆ Y ∧ Set.InjOn key Y ∧
    ∀ x ∈ l, ∃ y ∈ Y, key y = key x := by
  induction l with
  | nil => simpa [greedy] using hb
  | cons x l ih =>
    obtain ⟨hs,hB,hi,he⟩ := ih
    let Y := greedy key l B
    rw [greedy,List.toFinset_cons,insert_union]
    by_cases hx : key x ∈ Y.image key
    · rw [ite_eq_left hx]
      refine ⟨hs.trans (subset_insert _ _),hB,hi,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact mem_image.mp hx
      exact he _ h
    rw [ite_eq_right hx]
    refine ⟨insert_subset_insert _ hs,hB.trans (subset_insert _ _),?_,?_⟩
    · intro a ha b hb' heq
      rcases mem_insert.mp ha with rfl|ha₂ <;> rcases mem_insert.mp hb' with rfl|hb₂
      · rfl
      · exact (hx (mem_image.mpr ⟨_,hb₂,heq.symm⟩)).elim
      · exact (hx (mem_image.mpr ⟨_,ha₂,heq⟩)).elim
      exact hi ha₂ hb₂ heq
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact ⟨_,mem_insert_self _ _,rfl⟩
      obtain ⟨u,hu,hk⟩ := he _ h
      exact ⟨_,mem_insert_of_mem hu,hk⟩

variable [QCode I]
def edgeKeys (s : I → Finset V) (E : Finset I) (A : Finset V) :=
  greedy (side s A) E.serial ∅

theorem traces (s : I → Finset V) (E : Finset I) (A : Finset V) :
    Traces s E (edgeKeys s E A) A := by
  have h := greedy_ok (side s A) E.serial (B:=∅) (by simp)
  rw [serial_toFinset,union_empty] at h
  exact ⟨h.1,h.2.2.1,fun i hi => h.2.2.2 i (mem_serial.mpr hi)⟩

def pattern (s : I → Finset V) (E : Finset I) (v : V) :=
  E.filter fun i => v ∈ s i

omit [DecidableEq I] [QCode I] in
theorem pattern_eq : pattern s E x = pattern s E y ↔ Same s E x y := by
  constructor
  · intro h i hi
    have he : i ∈ pattern s E x ↔ i ∈ pattern s E y := by rw [h]
    simpa [pattern,hi] using he
  intro h
  exact filter_congr h

variable [QCode V]
def winners (s : I → Finset V) (E : Finset I) (A B : Finset V) :=
  greedy (pattern s E) A.serial B

omit [QCode I] in
theorem winners_ok (hb : B ⊆ A) (ha : Apart s E B) :
    let Y := winners s E A B
    Y ⊆ A ∧ B ⊆ Y ∧ Apart s E Y ∧ Represents s E A Y := by
  have h := greedy_ok (pattern s E) A.serial (B:=B)
    (fun _ hx _ hy he => ha _ hx _ hy (pattern_eq.mp he))
  rw [serial_toFinset,union_eq_left.mpr hb] at h
  refine ⟨h.1,h.2.1,fun _ hx _ hy he => h.2.2.1 hx hy (pattern_eq.mpr he),?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := h.2.2.2 _ (mem_serial.mpr hx)
  exact ⟨y,hy,pattern_eq.mp he.symm⟩
end Calc
end
end R67.Split
