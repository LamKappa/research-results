import RP.Ticket.Tolerance
namespace Tickets
open Finset
variable {I : Type} [DecidableEq I] [QCode I]
abbrev Record (I : Type) := Finset I × Fam I
abbrev Book (I : Type) := Finset (Record I)

variable {A C X : Finset I} {F : Fam I} {k m d h : ℕ} {i : I}

def valid (F : Fam I) (z : Record I) :=
  separate z.2 ∧ ∀ s ∈ z.2, z.1 ∪ s ∈ F

def recordCount (k d : ℕ) : ℕ → ℕ → ℕ
 | 0,_ => 0
 | h+1,m => 1 + tries k d m*k*recordCount k d h (nextTol k d m)

def listAt (F : Fam I) (k d : ℕ) : ℕ → ℕ → Finset I → Book I
 | 0,_,_ => ∅
 | h+1,m,C =>
   if C ∈ F then {(C,{∅})}
   else if tries k d m ≤ (arms F C).card then {(C,arms F C)}
   else (hull (arms F C)).biUnion fun i =>
      listAt F k d h (nextTol k d m) (insert i C)

omit [QCode I] in
theorem real_one (hc : C ∈ F) : valid F (C,{∅}) := by
  constructor
  · intro x hx y hy ne
    simp only [mem_singleton] at hx hy
    exact (ne (hx.trans hy.symm)).elim
  intro x hx
  simpa only [mem_singleton.mp hx, union_empty] using hc

theorem real_arms (F : Fam I) (C : Finset I) : valid F (C,arms F C) := by
  refine ⟨pack_separate _,?_⟩
  intro x hx
  obtain ⟨Y,hY,hc,rfl⟩ := arm_spec hx
  simpa only [union_sdiff_of_subset hc.1] using hY

theorem list_valid {z : Record I} (hz : z ∈ listAt F k d h m C) : valid F z := by
  induction h generalizing m C with
  | zero => simp [listAt] at hz
  | succ h ih =>
    rw [listAt] at hz
    split at hz
    next h => rw [mem_singleton] at hz; exact hz.symm ▸ real_one h
    split at hz
    · rw [mem_singleton] at hz; exact hz.symm ▸ real_arms _ _
    obtain ⟨_,_,ha⟩ := mem_biUnion.mp hz
    exact ih ha

theorem list_contains (hb : bounded F k) (hh : k+1 ≤ C.card+h)
    (hc : C ⊆ X) (hx : X ∈ F) :
    ∃ z ∈ listAt F k d h m C, C ⊆ z.1 ∧ z.1 ⊆ X := by
  induction h generalizing m C with
  | zero =>
    have hl := (card_le_card hc).trans (hb X hx)
    omega
  | succ h ih =>
    rw [listAt]
    by_cases he : C ∈ F
    · rw [ite_eq_left he]
      exact ⟨_,mem_singleton_self _,Subset.rfl,hc⟩
    rw [ite_eq_right he]
    split
    · exact ⟨_,mem_singleton_self _,Subset.rfl,hc⟩
    have hs : C ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨hc,fun h => he (h.symm ▸ hx)⟩
    obtain ⟨j,hj,hc',hr⟩ := arm_hits hx hs
    have hh' : k+1 ≤ (insert j C).card+h := by
      rw [card_insert_of_notMem hc']; omega
    obtain ⟨z,hz,hj',hf⟩ := ih (m:=nextTol k d m) hh' (insert_subset hj hc)
    exact ⟨z,mem_biUnion.mpr ⟨j,hr,hz⟩,(subset_insert j C).trans hj',hf⟩

theorem list_limit (F : Fam I) (hb : bounded F k) (d h m : ℕ) (C : Finset I) :
    (listAt F k d h m C).card ≤ recordCount k d h m := by
  induction h generalizing m C with
  | zero => simp [listAt,recordCount]
  | succ h ih =>
    rw [listAt,recordCount]
    split
    · rw [card_singleton];omega
    split
    · rw [card_singleton];omega
    next hlt =>
      have ha := (hull_card (arm_bound (C:=C) hb)).trans
        (Nat.mul_le_mul_right k (Nat.le_of_not_ge hlt))
      apply (card_biUnion_le_card_mul _ _ _ (fun i _ => ih _ (insert i C))).trans
      exact (Nat.mul_le_mul_right _ ha).trans (Nat.le_add_left _ _)

end Tickets
