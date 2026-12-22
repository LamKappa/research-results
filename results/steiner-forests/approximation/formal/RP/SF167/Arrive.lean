import RP.SF167.Diary
namespace R67.Clusters
noncomputable section
open Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {S : Finset X} {x y z w : X}
    {i j k l : Bool} {s t q r : ℚ}

namespace Diary
variable {a : Diary X} {M : Paired X}


omit [DecidableEq X] in
theorem record_ok (hv : a.Valid S s M) (hs : s ≤ t) (ht : ∀ x ∈ S,t ≤ a.age x) :
    a.Valid S t (a.record M s t) := by
  constructor
  · intro x i y j hx hy he
    rcases he with he|⟨_,_,_,he⟩
    · exact hv.apart hx hy he
    exact a.apart he
  · intro x i y j hx hy he
    rcases he with he|⟨u,hu,hu',he⟩
    · exact .inl (hv.swap hx hy he)
    exact .inr ⟨u,hu,hu',a.flip he⟩
  · intro x i y j z k hx hy hz he hf
    rcases he with he|⟨u,hu,hu',he⟩ <;> rcases hf with hf|⟨v,hw,hw',hf⟩
    · exact hv.only hx hy hz he hf
    · exact a.compete hw (hw'.trans (ht y hy)) (hv.witnessed hx hy he) hf (hv.apart hx hy he)
    · exact (a.compete hu (hu'.trans (ht z hz)) (hv.witnessed hx hz hf) he (hv.apart hx hz hf)).symm
    rcases le_total u v with h|h
    · exact a.coincide h (hw'.trans (ht y hy)) he hf
    exact (a.coincide h (hu'.trans (ht z hz)) hf he).symm
  · intro x i y j hx hy he
    rcases he with he|⟨u,_,hu',he⟩
    · exact a.hold hs (hv.witnessed hx hy he)
    exact a.hold hu' (a.retain he)
  intro x i y j q z hx hy he hq hm
  have h₁ := hq.trans (ht y hy)
  rcases he with he|⟨u,_,hu,he⟩
  · rcases le_or_gt q s with hl|hl
    · exact hv.reserve hx hy he hl hm
    exact a.track hl h₁ (hv.witnessed hx hy he) (hv.apart hx hy he) hm
  rcases le_total u q with h|h
  · exact a.prior h h₁ he hm
  exact a.after h hm he

omit [DecidableEq X] in
theorem Valid.back (hv : a.Valid S s M) (hx : x ∈ S) (hy : y ∈ S)
    (he : Meets M x y) : Meets M y x := by
  obtain ⟨i,j,h⟩ := he
  exact ⟨j,i,hv.swap hx hy h⟩

omit [DecidableEq X] in
theorem Valid.one (hv : a.Valid S s M) (hx : x ∈ S) (hy : y ∈ S)
    (he : Meets M x y) (hs : a.age x ≤ s) (hl : a.Lead x z) : y=z := by
  obtain ⟨_,_,h⟩ := he
  obtain ⟨_,hm⟩ := hl
  exact hv.reserve hx hy h ((a.due hm).1.trans hs) hm

theorem Valid.size (hv : a.Valid S s M) (hx : x ∈ S) : (upon S M x).card ≤ 2 := by
  let N := fun i => (S.erase x).filter fun y => ∃ j,M x i y j
  have he (b : Bool) : (N b).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy,j,hj⟩ := mem_filter.mp hy
    obtain ⟨hz,k,hk⟩ := mem_filter.mp hz
    exact hv.only hx (mem_erase.mp hy).2 (mem_erase.mp hz).2 hj hk
  have hs : upon S M x ⊆ N false ∪ N true := by
    intro y hy
    obtain ⟨hy,i,j,hi⟩ := mem_filter.mp hy
    cases i
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,j,hi⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hy,j,hi⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add (he _) (he _)))
end Diary
end
end R67.Clusters
