import RP.SF167.WitnessFan
import RP.SF167.Leader
namespace R67.Clusters
noncomputable section
open Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {S : Finset X} {x y z w : X}
    {i j k l : Bool} {s t q r : ℚ}

namespace Diary
variable {a : Diary X} {M : Paired X}


omit [DecidableEq X] in
theorem pick (a : Diary X) (hs : S.Nonempty) : ∃ x ∈ S,
    (∀ y ∈ S,a.age x ≤ a.age y) ∧ ∀ y ∈ S,¬a.ties y x := by
  obtain ⟨v,hv,hm⟩ := exists_min_image S a.age hs
  obtain ⟨x,hx,h₁⟩ := exists_min_image _ a.tie
    (show (S.filter fun y => a.age y=a.age v).Nonempty from ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩)
  obtain ⟨h₀,h₂⟩ := mem_filter.mp hx
  refine ⟨x,h₀,fun y hy => h₂.trans_le (hm _ hy),?_⟩
  intro y hy ht
  rcases ht with h|⟨h,h'⟩
  · exact h.not_ge (h₂.trans_le (hm _ hy))
  exact h'.not_ge (h₁ y (mem_filter.mpr ⟨hy,h.trans h₂⟩))

theorem ordered (hv : a.Valid S s M) (hs : ∀ x ∈ S,s ≤ a.age x) :
    Thin S (a.all s M) := by
  induction S using Finset.strongInductionOn generalizing s M with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hn
    · subst S;exact vacuous _
    obtain ⟨x,hx,hmin,horder⟩ := a.pick hn
    let M' := a.record M s (a.age x)
    have hv' : a.Valid S (a.age x) M' := record_ok hv (hs _ hx) hmin
    have hr := removed hv' hx horder
    have ht := ih _ (erase_ssubset hx) hr (fun y hy => hmin _ (mem_erase.mp hy).2)
    refine grow hx (filter_subset ..) ((select_two hv' hx).trans (by decide)) ?_ ?_ ht
    · intro y hy hne h
      have hz := h.elim id (all_swap hv hy hx)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hy⟩,
        party hv' hx horder hy (during hz _)⟩
    intro y hy z hz hn he
    left
    rcases he with h|⟨h₁,h₂⟩
    · rcases during h (a.age x) with ⟨i,j,h⟩|h
      · exact .inl ⟨i,j,.inl h⟩
      exact .inr h
    exact .inl (clique hv' hx hn h₁ h₂)

def graph (a : Diary X) (x y : X) :=
  (∃ t,Meets (a.hit t) x y) ∨ a.Lead x y ∨ a.Lead y x

theorem thin (a : Diary X) (S : Finset X) : Thin S a.graph := by
  have hv : a.Valid S 0 (fun _ _ _ _ => False) :=
    ⟨by simp,by simp,by simp,by simp,by simp⟩
  apply (ordered hv (fun x _ => a.nonneg x)).weaken
  intro x _ y _ _ he
  left
  right
  rcases he with ⟨t,i,j,ht⟩|h
  · exact .inl ⟨t,(a.openAt ht).1,i,j,ht⟩
  exact .inr h
end Diary
end
end R67.Clusters
