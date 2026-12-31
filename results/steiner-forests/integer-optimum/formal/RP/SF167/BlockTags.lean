import RP.SF167.Cone
namespace R67.Clusters
noncomputable section
open Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {A S L B : Finset X} {x y z : X} {K : ℕ} {R : X → X → Prop}


structure Tags (A : Finset X) (K : ℕ) (f : X → X) : Prop where
  home : ∀ x ∈ A,f x ∈ A
  size : ∀ z,(A.filter fun x => f x=z).card ≤ K

variable {f h : X → X}

theorem Tags.plus (hf : Tags A K f) (hh : Tags B K h) (hd : Disjoint A B)
    {u : X → X} (ha : ∀ x ∈ A,u x=f x) (hb : ∀ x ∈ B,u x=h x) :
    Tags (A∪B) K u := by
  constructor
  · intro x hx
    rcases mem_union.mp hx with h'|h'
    · rw [ha _ h'];exact mem_union_left _ (hf.home _ h')
    rw [hb _ h'];exact mem_union_right _ (hh.home _ h')
  intro z
  by_cases hz : z ∈ A
  · refine (card_le_card ?_).trans (hf.size z)
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    rcases mem_union.mp hy with e|e
    · exact mem_filter.mpr ⟨e,(ha _ e).symm.trans hy'⟩
    rw [hb _ e] at hy'
    exact (disjoint_left.mp hd hz (hy' ▸ hh.home y e)).elim
  refine (card_le_card ?_).trans (hh.size z)
  intro y hy
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  rcases mem_union.mp hy with e|e
  · rw [ha _ e] at hy'
    exact (hz (hy' ▸ hf.home y e)).elim
  exact mem_filter.mpr ⟨e,(hb _ e).symm.trans hy'⟩

theorem Tags.single (x : X) (hk : 1≤K) : Tags {x} K id := by
  refine ⟨fun _ h => h,fun z => (card_filter_le _ _).trans ?_⟩
  rwa [card_singleton]

def paste (A : Finset X) (f h : X → X) := fun x => if x ∈ A then f x else h x
theorem paste_on (f h : X → X) (hx : x ∈ A) : paste A f h x=f x := ite_eq_left hx
theorem paste_off (f h : X → X) (hx : x ∉ A) : paste A f h x=h x := ite_eq_right hx
theorem Tags.paste_ok (hf : Tags A K f) (hh : Tags B K h) (hd : Disjoint A B) :
    Tags (A∪B) K (paste A f h) :=
  hf.plus hh hd (fun _ hx => paste_on f h hx)
    fun _ hx => paste_off f h (disjoint_right.mp hd hx)

namespace Fan
variable {a : Fan S}
def keeps (a : Fan S) (A B : Finset X) (f : X → X) :=
  ∀ x ∈ A,∀ y ∈ A,y ∈ a.later x → x ∉ B → y ∉ B → f x=f y

theorem short (a : Fan S) (h : A ⊆ S) (hc : ∀ x ∈ A,(a.cone A x).card ≤ K) :
    ∃ f,Tags A K f ∧ a.keeps A ∅ f := by
  obtain ⟨f,hf,he⟩ := a.branches h
  refine ⟨f,⟨fun x hx => (hf _ hx).src,?_⟩,fun x hx y hy h' _ _ => he x hx y hy h'⟩
  intro z
  rcases (A.filter fun x => f x=z).eq_empty_or_nonempty with hz|⟨w,hw⟩
  · rw [hz,card_empty];exact Nat.zero_le _
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  refine (card_le_card ?_).trans (hc z (hw' ▸ (hf _ hw).src))
  intro u hu
  obtain ⟨hu,eu⟩ := mem_filter.mp hu
  exact in_cone.mpr (eu ▸ hf _ hu)

theorem excise (a : Fan S) (hk : 1≤K) (h : A ⊆ S) (hx : x ∈ A)
    (hm : ∀ y ∈ A,a.time y < a.time x → (a.cone A y).card ≤ K) :
    ∃ f,Tags (a.cone A x) K f ∧ a.keeps (a.cone A x) {x} f := by
  let C := a.cone A x
  have h₀ : x ∈ C := in_cone.mpr (.root hx)
  have hs : C.erase x ⊆ A := (erase_subset _ _).trans (a.subcone A x)
  have he (y) (hy : y ∈ C.erase x) : (a.cone (C.erase x) y).card ≤ K := by
    have hw := in_cone.mp (mem_erase.mp hy).2
    have hl : a.time y ≠ a.time x := fun he =>
      (mem_erase.mp hy).1 (a.uniq (h (hs hy)) (h hx) he)
    exact (card_le_card (a.cones_mono y hs)).trans
      (hm _ (hs hy) (lt_of_le_of_ne (hw.order h) hl))
  obtain ⟨f,hf,hf'⟩ := a.short (hs.trans h) he
  have hd : Disjoint (C.erase x) {x} := by simp
  have hg := hf.paste_ok (Tags.single x hk) hd
  rw [union_singleton,insert_erase h₀] at hg
  refine ⟨_,hg,?_⟩
  intro v hv w hw h' hv' hw'
  have v₀ : v ∈ C.erase x := mem_erase.mpr ⟨fun h => hv' (mem_singleton.mpr h),hv⟩
  have w₀ : w ∈ C.erase x := mem_erase.mpr ⟨fun h => hw' (mem_singleton.mpr h),hw⟩
  rw [paste_on _ _ v₀,paste_on _ _ w₀]
  exact hf' _ v₀ _ w₀ h' (notMem_empty _) (notMem_empty _)
end Fan
end
end R67.Clusters
