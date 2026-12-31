import RP.Exact.Codec
namespace Tickets
open Finset
variable {I : Type} [DecidableEq I]

/-- A family of supports. All restriction and lifting steps keep the map to the
preceding family. Duplicate input column IDs are resolved in the final decoder. -/
abbrev Fam (I : Type) := Finset (Finset I)
variable {A C S X : Finset I} {F G : Fam I} {i : I} {k : ℕ}

def bounded (F : Fam I) (k : ℕ) : Prop := ∀ X ∈ F, X.card ≤ k
def inside (F : Fam I) (A : Finset I) : Prop := ∀ X ∈ F, X ⊆ A
def separate (F : Fam I) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → Disjoint X Y

def hull (F : Fam I) : Finset I := F.biUnion id

@[simp] theorem mem_hull : i ∈ hull F ↔ ∃ X ∈ F, i ∈ X := by
  simp [hull]

theorem hull_card (h : bounded F k) : (hull F).card ≤ F.card*k :=
  card_biUnion_le_card_mul F id k h

def pack : List (Finset I) → Fam I
 | [] => ∅
 | X::xs =>
     let R := pack xs
     if Disjoint X (hull R) then insert X R else R

theorem in_pack {xs : List (Finset I)} (h : X ∈ pack xs) : X ∈ xs := by
  induction xs with
  | nil => simp [pack] at h
  | cons a l ih =>
    rw [pack] at h
    split at h
    · exact List.mem_cons.mpr ((mem_insert.mp h).imp_right ih)
    · exact List.mem_cons.mpr (.inr (ih h))

theorem pack_separate (xs : List (Finset I)) : separate (pack xs) := by
  induction xs with
  | nil => simp [pack,separate]
  | cons X xs ih =>
    rw [pack]
    split
    next h =>
      intro a ha b hb ne
      have hx : ∀ Z ∈ pack xs, Disjoint X Z := fun Z hz =>
        disjoint_left.mpr fun i hi hi' => disjoint_left.mp h hi (mem_hull.mpr ⟨Z,hz,hi'⟩)
      rcases mem_insert.mp ha with hax|ha'
      · subst a
        rcases mem_insert.mp hb with hbx|hb'
        · exact False.elim (ne hbx.symm)
        exact hx _ hb'
      rcases mem_insert.mp hb with hbx|hb'
      · subst b
        exact (hx _ ha').symm
      exact ih _ ha' _ hb' ne
    exact ih

theorem pack_hits {xs : List (Finset I)} (h : X ∈ xs) (hne : X.Nonempty) :
    ∃ i ∈ X, i ∈ hull (pack xs) := by
  induction xs with
  | nil => simp at h
  | cons a l ih =>
    rw [pack]
    rcases List.mem_cons.mp h with ha|ha
    · subst a
      split
      · obtain ⟨i,hi⟩ := hne
        exact ⟨i,hi,mem_hull.mpr ⟨X,mem_insert_self ..,hi⟩⟩
      next hd => exact not_disjoint_iff.mp hd
    obtain ⟨i,hi,hj⟩ := ih ha
    refine ⟨i,hi,?_⟩
    split
    · obtain ⟨Y,hy,hi'⟩ := mem_hull.mp hj
      exact mem_hull.mpr ⟨Y,mem_insert_of_mem hy,hi'⟩
    exact hj

def leaves (F : Fam I) (C : Finset I) :=
  (F.filter fun X => C ⊂ X).image fun X => X \ C

theorem leaf_spec : X ∈ leaves F C ↔ ∃ Y ∈ F, C ⊂ Y ∧ Y \ C = X := by
  simp [leaves,and_assoc]

variable [QCode I]

def arms (F : Fam I) (C : Finset I) := pack (leaves F C).serial

theorem arm_spec (h : X ∈ arms F C) : ∃ Y ∈ F, C ⊂ Y ∧ Y \ C = X :=
  leaf_spec.mp (mem_serial.mp (in_pack h))

theorem arm_hits (hx : X ∈ F) (hc : C ⊂ X) :
    ∃ i ∈ X, i ∉ C ∧ i ∈ hull (arms F C) := by
  have h : X \ C ∈ leaves F C := leaf_spec.mpr ⟨_,hx,hc,rfl⟩
  obtain ⟨i,hi,hb⟩ := pack_hits (mem_serial.mpr h) (sdiff_nonempty.mpr hc.2)
  exact ⟨i,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2,hb⟩

theorem arm_bound (h : bounded F k) : bounded (arms F C) k := by
  intro X hx
  obtain ⟨Y,hy,_,rfl⟩ := arm_spec hx
  exact (card_le_card sdiff_subset).trans (h _ hy)

theorem arm_outside (hi : i ∈ hull (arms F C)) : i ∉ C := by
  obtain ⟨X,hx,hi⟩ := mem_hull.mp hi
  obtain ⟨Y,_,_,rfl⟩ := arm_spec hx
  exact (mem_sdiff.mp hi).2

end Tickets
