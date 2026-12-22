import RP.SF167.TwoPort
/-! One extra neighbor can be specified by a later solo interval,
provided the request propagates through earlier filled contacts. -/
namespace R67.Clusters.Diary
noncomputable section
open Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {S : Finset X} {x y z : X} {s t : ℚ}
    {a : Diary X} {M : Paired X} {R : X → X → Prop}


structure Supplement (a : Diary X) (R : X → X → Prop) where
  joined : ℚ → X → X → Prop
  persists : ∀ {s t x y}, s ≤ t → joined s x y → joined t x y
  through : ∀ {s x y z}, joined s x y → joined s y z → joined s x z
  hit : ∀ {s x i y j}, a.hit s x i y j → joined s x y
  lead : ∀ {x y}, a.Lead x y → joined (a.age x) x y
  later : ∀ {x y}, R x y → a.age x < a.age y
  unique : ∀ {x y z}, R x y → R x z → y=z
  pass : ∀ {x y z}, R x y → y ≠ z → a.age x ≤ a.age z → joined (a.age x) x z → R z y

namespace Supplement
variable (b : Supplement a R)
def On (s : ℚ) (M : Paired X) := ∀ ⦃x i y j⦄, M x i y j → b.joined s x y

omit [DecidableEq X] in
theorem record_on (hn : b.On s M) (ht : s ≤ t) : b.On t (a.record M s t) := by
  intro x i y j hm
  rcases hm with he|⟨u,_,hu,h⟩
  · exact b.persists ht (hn he)
  exact b.persists hu (b.hit h)

omit [DecidableEq X] in
theorem erase_on (hn : b.On s M) (x : X) : b.On s (remove M x) := by
  intro y i z j hh
  rcases hh with hm|⟨_,_,_,hy,hz⟩
  · exact hn hm
  exact b.through (hn hy) (hn hz)

theorem same_crew (hn : b.On (a.age x) M)
    (hy : y ∈ a.crew S M x) : b.joined (a.age x) x y := by
  rcases (mem_filter.mp hy).2 with ⟨i,j,h⟩|h
  · exact hn h
  exact b.lead h

def close (a : Diary X) (R : X → X → Prop) (S : Finset X) (M : Paired X) (x : X) :=
  a.crew S M x ∪ ((S.erase x).filter (R x))

include b in
theorem size_three (hv : a.Valid S (a.age x) M) (hx : x ∈ S) :
    (close a R S M x).card ≤ 3 := by
  have hs : ((S.erase x).filter (R x)).card ≤ 1 :=
    card_le_one.mpr fun _ h₁ _ h₂ => b.unique (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
  exact (card_union_le ..).trans (Nat.add_le_add (select_two hv hx) hs)

theorem ordered (hv : a.Valid S s M) (hn : b.On s M) (hs : ∀ x ∈ S,s ≤ a.age x) :
    Thin S (fun x y => a.all s M x y ∨ R x y) := by
  induction S using Finset.strongInductionOn generalizing s M with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · subst S;exact vacuous _
    obtain ⟨x,hx,hmin,horder⟩ := a.pick hne
    let M' := a.record M s (a.age x)
    have hv' : a.Valid S (a.age x) M' := record_ok hv (hs _ hx) hmin
    have hn' : b.On (a.age x) M' := b.record_on hn (hs _ hx)
    have hr := removed hv' hx horder
    have ht := ih _ (erase_ssubset hx) hr (b.erase_on hn' x)
      (fun y hy => hmin _ (mem_erase.mp hy).2)
    refine grow hx (union_subset (filter_subset ..) (filter_subset ..))
      (b.size_three hv' hx) ?_ ?_ ht
    · intro y hy hne h
      have hy₀ := mem_erase.mpr ⟨hne,hy⟩
      have hz : a.all s M x y ∨ R x y := by
        rcases h with h|h|h
        · exact h
        · exact .inl (all_swap hv hy hx h)
        exact ((b.later h).not_ge (hmin _ hy)).elim
      rcases hz with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hy₀,party hv' hx horder hy (during h _)⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hy₀,h⟩)
    intro y hy z hz hne he
    rcases he with (h|h)|⟨h₁,h₂⟩
    · left;left
      rcases during h (a.age x) with ⟨i,j,h⟩|h
      · exact .inl ⟨i,j,.inl h⟩
      exact .inr h
    · exact .inl (.inr h)
    rcases mem_union.mp h₁ with hy'|hy' <;> rcases mem_union.mp h₂ with hz'|hz'
    · exact .inl (.inl (.inl (clique hv' hx hne hy' hz')))
    · exact .inl (.inr (b.pass (mem_filter.mp hz').2 hne.symm
        (hmin _ (mem_erase.mp hy).2) (b.same_crew hn' hy')))
    · exact .inr (.inr (b.pass (mem_filter.mp hy').2 hne
        (hmin _ (mem_erase.mp hz).2) (b.same_crew hn' hz')))
    exact (hne (b.unique (mem_filter.mp hy').2 (mem_filter.mp hz').2)).elim

include b in
theorem thin_three (S : Finset X) : Thin S (fun x y => a.graph x y ∨ R x y) := by
  have hv : a.Valid S 0 (fun _ _ _ _ => False) := ⟨by simp,by simp,by simp,by simp,by simp⟩
  have hd : b.On 0 (fun _ _ _ _ => False) := by intro _ _ _ _ h;contradiction
  apply (b.ordered hv hd (fun x _ => a.nonneg x)).weaken
  intro x _ y _ _ he
  left
  rcases he with (⟨t,i,j,ht⟩|h)|h
  · exact .inl (.inr (.inl ⟨t,(a.openAt ht).1,i,j,ht⟩))
  · exact .inl (.inr (.inr h))
  exact .inr h

end Supplement
end
end R67.Clusters.Diary
