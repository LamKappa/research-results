import RP.SF167.Withdraw
namespace R67.Clusters
noncomputable section
open Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {S : Finset X} {x y z w : X}
    {i j k l : Bool} {s t q r : ℚ}

namespace Diary
variable {a : Diary X} {M : Paired X}


omit [DecidableEq X] in
theorem all_swap (hv : a.Valid S s M)
    (hx : x ∈ S) (hy : y ∈ S) (h : a.all s M x y) : a.all s M y x := by
  rcases h with h|⟨t,ht,i,j,h⟩|h|h
  · exact .inl (hv.back hx hy h)
  · exact .inr (.inl ⟨t,ht,j,i,a.flip h⟩)
  · exact .inr (.inr (.inr h))
  exact .inr (.inr (.inl h))

omit [DecidableEq X] in
theorem during (h : a.all s M x y) (t : ℚ) :
    a.all t (a.record M s t) x y := by
  rcases h with ⟨i,j,h⟩|⟨u,hu,i,j,h⟩|h
  · exact .inl ⟨i,j,.inl h⟩
  · rcases le_or_gt u t with hl|hl
    · exact .inl ⟨i,j,.inr ⟨u,hu,hl,h⟩⟩
    exact .inr (.inl ⟨u,hl,i,j,h⟩)
  exact .inr (.inr h)

omit [DecidableEq X] in
theorem party (_hv : a.Valid S (a.age x) M)
    (_hx : x ∈ S) (hm : ∀ y ∈ S,¬a.ties y x) (hy : y ∈ S)
    (he : a.all (a.age x) M x y) :
    Meets M x y ∨ a.Lead x y := by
  rcases he with he|⟨t,ht,i,j,h⟩|h|h
  · exact .inl he
  · exact (ht.not_ge (a.openAt h).2).elim
  · exact .inr h
  exact (hm _ hy (later h)).elim

def crew (a : Diary X) (S : Finset X) (M : Paired X) (x : X) :=
  (S.erase x).filter fun y => Meets M x y ∨ a.Lead x y

theorem select_two (hv : a.Valid S (a.age x) M) (hx : x ∈ S) :
    (a.crew S M x).card ≤ 2 := by
  by_cases h : ∃ y,a.Lead x y
  · obtain ⟨y,hy⟩ := h
    have h₁ (z) (hz : z ∈ a.crew S M x) : z=y := by
      obtain ⟨ht,hh⟩ := mem_filter.mp hz
      exact hh.elim (fun e => hv.one hx (mem_erase.mp ht).2 e le_rfl hy)
        (fun e => unique_lead e hy)
    exact le_trans (card_le_one.mpr fun z hz w hw => (h₁ z hz).trans (h₁ w hw).symm)
      (by decide)
  refine (card_le_card ?_).trans (hv.size hx)
  intro y hy
  obtain ⟨ht,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨ht,he.resolve_right fun hh => h ⟨_,hh⟩⟩

theorem clique (hv : a.Valid S (a.age x) M) (hx : x ∈ S)
    (hn : y ≠ z) (hy : y ∈ a.crew S M x) (hz : z ∈ a.crew S M x) :
    Meets (remove M x) y z := by
  obtain ⟨hy,he₁⟩ := mem_filter.mp hy
  obtain ⟨hz,he₂⟩ := mem_filter.mp hz
  have h₁ := (mem_erase.mp hy).2
  have h₂ := (mem_erase.mp hz).2
  rcases he₁ with h₃|h₃ <;> rcases he₂ with h₄|h₄
  · obtain ⟨i,j,h₅⟩ := h₃
    obtain ⟨l,k,h₆⟩ := h₄
    exact ⟨j,k,.inr ⟨hn,i,l,hv.swap hx h₁ h₅,h₆⟩⟩
  · exact (hn (hv.one hx h₁ h₃ le_rfl h₄)).elim
  · exact (hn (hv.one hx h₂ h₄ le_rfl h₃).symm).elim
  · exact (hn (unique_lead h₃ h₄)).elim
end Diary
end
end R67.Clusters
