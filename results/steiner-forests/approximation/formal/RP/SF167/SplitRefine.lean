import RP.SF167.SplitKit
/-! Adding separating cuts one at a time. Repeated zero-cost and parallel
splits need no special time convention. -/
namespace R67.Split
noncomputable section
open Finset
variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {s : I → Finset V} {E R T : Finset I} {S A B : Finset V} {x y u v : V} {i : I}

omit [DecidableEq V] in
theorem split_pick (hxy : Same s R x y) (h : ¬(x ∈ s i ↔ y ∈ s i))
    (hu : Same s R u x) :
    Same s (insert i R) u x ∨ Same s (insert i R) u y := by
  by_cases hx : u ∈ s i ↔ x ∈ s i
  · exact Or.inl (hu.insert hx)
  · apply Or.inr
    apply (hu.trans hxy).insert
    by_cases hp : x ∈ s i
    · exact iff_of_false (fun hu => hx (iff_of_true hu hp)) (fun hy => h (iff_of_true hp hy))
    · exact iff_of_true (by by_contra hn; exact hx (iff_of_false hn hp))
        (by by_contra hn; exact h (iff_of_false hp hn))

omit [DecidableEq V] in
theorem unsplit (hn : Nested s E) (hr : R ⊆ E) (hi : i ∈ E)
    (hx : x ∈ S) (hy : y ∈ S)
    (hxy : Same s R x y) (hne : ¬(x ∈ s i ↔ y ∈ s i))
    (hb : Untouched s (insert i R) S B) :
    Untouched s R S B := by
  have hx' : ∀ b ∈ B, ¬Same s R b x := by
    intro b h hbx
    exact (split_pick hxy hne hbx).elim (hb.2 b h x hx) (hb.2 b h y hy)
  constructor
  · intro a ha b hba hab
    by_cases h : a ∈ s i ↔ b ∈ s i
    · exact hb.1 _ ha _ hba (hab.insert h)
    exact False.elim (hx' a ha (same_block hn hr hi hab hxy h hne))
  · intro a ha b hba hab
    by_cases h : a ∈ s i ↔ b ∈ s i
    · exact hb.2 _ ha _ hba (hab.insert h)
    exact hx' a ha (same_block hn hr hi hab hxy h hne)

omit [DecidableEq V] in
/-- Extend only where two selected terminals still share a block. -/
theorem refine_cuts (hn : Nested s E) (hr : R ⊆ E) (hs : Apart s E S) :
    ∃ T, R ⊆ T ∧ T ⊆ E ∧ Apart s T S ∧
      ∀ B, Untouched s T S B → Untouched s R S B := by
  classical
  suffices h : ∀ D : Finset I, ∀ R ⊆ E, E \ R = D →
      ∃ T, R ⊆ T ∧ T ⊆ E ∧ Apart s T S ∧
        ∀ B, Untouched s T S B → Untouched s R S B from h _ R hr rfl
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro R hr eq
    by_cases hx : Apart s R S
    · exact ⟨R,Subset.refl _,hr,hx,fun _ h => h⟩
    unfold Apart at hx
    push Not at hx
    obtain ⟨x,hx,y,hy,hxy,hd⟩ := hx
    have hns : ¬Same s E x y := fun h => hd (hs _ hx _ hy h)
    unfold Same at hns
    push Not at hns
    obtain ⟨i,hi,hcut⟩ := hns
    have he : ¬(x ∈ s i ↔ y ∈ s i) := fun h => hcut.elim
      (fun hx' => hx'.2 (h.mp hx'.1)) (fun hy' => hy'.1 (h.mpr hy'.2))
    have him : i ∉ R := fun h => he (hxy _ h)
    have hsub : E \ insert i R ⊂ D := by
      rw [← eq]
      apply (ssubset_iff_of_subset (sdiff_subset_sdiff (Subset.refl _) (subset_insert i R))).mpr
      exact ⟨i,mem_sdiff.mpr ⟨hi,him⟩,fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)⟩
    obtain ⟨T,h1,h2,h3,h4⟩ := ih _ hsub (insert i R) (insert_subset hi hr) rfl
    exact ⟨T,(subset_insert _ _).trans h1,h2,h3,
      fun _ hb => unsplit hn hr hi hx hy hxy he (h4 _ hb)⟩

/-- j compatible cuts induce at most j+1 cells. -/
theorem cells (hn : Nested s E) (ha : Apart s E A) : A.card ≤ E.card + 1 := by
  induction E using Finset.induction_on generalizing A with
  | empty =>
    exact card_le_one.mpr fun _ hx _ hy => ha _ hx _ hy (by simp [Same])
  | @insert i E hi ih =>
    have he := hn.sub (subset_insert i E)
    rw [card_insert_of_notMem hi]
    by_cases h : Apart s E A
    · exact (ih he h).trans (Nat.le_succ _)
    unfold Apart at h
    push Not at h
    obtain ⟨x,hx,y,hy,hxy,hne⟩ := h
    have hd : ¬(x ∈ s i ↔ y ∈ s i) :=
      fun e => hne (ha _ hx _ hy (hxy.insert e))
    have hs : Apart s E (A.erase x) := by
      intro u hu v hv huv
      have hu' := mem_erase.mp hu
      have hv' := mem_erase.mp hv
      by_cases h1 : u ∈ s i ↔ v ∈ s i
      · exact ha _ hu'.2 _ hv'.2 (huv.insert h1)
      have hx' := same_block hn (subset_insert _ _) (mem_insert_self _ _) huv hxy h1 hd
      have hy' := huv.symm.trans hx'
      have h2 := (split_pick hxy hd hx').resolve_left
        (fun eq => hu'.1 (ha _ hu'.2 _ hx eq))
      have h3 := (split_pick hxy hd hy').resolve_left
        (fun eq => hv'.1 (ha _ hv'.2 _ hx eq))
      exact ha _ hu'.2 _ hv'.2 (h2.trans h3.symm)
    have hh := ih he hs
    rw [card_erase_of_mem hx] at hh
    omega

end
end R67.Split
