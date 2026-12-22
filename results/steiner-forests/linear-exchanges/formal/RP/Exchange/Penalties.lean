import RP.Exchange.Sequences
/-! Uniform terminal rewards. Temporary edges are charged once apiece,
even if several end at the same vertex. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section

variable {V C I : Type} [DecidableEq C] [DecidableEq V]
theorem link_labels (K : Finset (V × V)) (χ : V → C) :
    ∃ f : C → C, (∀ p ∈ K, f (χ p.1) = f (χ p.2)) ∧
      ∀ S : Finset C, S.card ≤ (S.image f).card + K.card := by
  let A := K ×ˢ (univ : Finset Bool)
  let v := fun x : (V × V) × Bool => χ (if x.2 then x.1.1 else x.1.2)
  obtain ⟨f,hf,hc⟩ := identify A Prod.fst v
  have he : A.image Prod.fst = K := by
    ext p
    constructor
    · rintro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_product.mp hx).1
    exact fun h => mem_image.mpr ⟨(p,true),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩
  refine ⟨f,?_,?_⟩
  · intro p hp
    exact hf (p,true) (mem_product.mpr ⟨hp,mem_univ _⟩)
      (p,false) (mem_product.mpr ⟨hp,mem_univ _⟩) rfl
  intro S
  specialize hc S
  rw [he,show A.card = K.card*2 by simp [A]] at hc
  omega

omit [DecidableEq C] [DecidableEq V] in
theorem image_mono_map {U : Type} (s : Finset I) [DecidableEq U] [DecidableEq C]
    (f : I → U) (g : I → C) (h : ∀ x y, f x = f y → g x = g y) :
    (s.image g).card ≤ (s.image f).card := by
  have hx : ∀ z ∈ s.image g, ∃ i ∈ s, g i = z := fun _ hz => mem_image.mp hz
  by_cases hs : s.Nonempty
  · let a (z : C) := if hz : z ∈ s.image g then (hx z hz).choose else hs.choose
    apply card_le_card_of_injOn (fun z => f (a z))
    · intro z hz
      simp only [Finset.mem_coe] at hz ⊢
      rw [show a z = _ from dite_eq_left hz]
      exact mem_image_of_mem _ (hx z hz).choose_spec.1
    intro u hu w hw he
    simp only [Finset.mem_coe] at hu hw
    simp only [a,dite_eq_left hu,dite_eq_left hw] at he
    exact (hx u hu).choose_spec.2.symm.trans
      ((h _ _ he).trans (hx w hw).choose_spec.2)
  simp [not_nonempty_iff_eq_empty.mp hs]

variable {d b n : ℕ} (R : Finset (Old d b n)) (A : Finset (Leaf d b n))
    (g : Diagram d b n) (K : Finset (Vertex d b n × Vertex d b n))

def markedClass (x : Leaf d b n) : Set (Vertex d b n) :=
  (augmented g.graph).Reach (granted (tagSet R A) K) (terminal x)
def chargeCount := (univ.image (markedClass R A g K)).card
def fullTags := (univ : Finset (Leaf d b n)).image (mark R)
def isolated : ℕ := if none ∈ fullTags R then 0 else 1

theorem tag_balance : (fullTags R).card + isolated R = (tags R univ).card + 1 := by
  change _ = ((fullTags R).erase none).card + 1
  unfold isolated
  split
  next h => simpa only [add_zero] using (card_erase_add_one h).symm
  next h => rw [erase_eq_of_notMem h]

theorem lift_color (φ : Part d b n → Part d b n) (hφ : g.agrees R (g.active A) φ) :
    ∃ χ : Vertex d b n → Part d b n, (∀ x, χ (terminal x) = φ (mark R x)) ∧
      ∀ e ∈ tagSet R A, χ (g.graph.ends e).1 = χ (g.graph.ends e).2 := by
  let ψ := fun G => if h : ∃ x ∈ A, g.supplier x = G then φ (mark R h.choose) else none
  let χ : Vertex d b n → Part d b n := Sum.elim (φ ∘ partOf R) ψ
  refine ⟨χ,fun _ => rfl,?_⟩
  rintro (e|x) he
  · exact parent_color R φ ψ (kept_old.mp (mem_listed.mp he))
  have hx := kept_new.mp (mem_listed.mp he)
  have hs : ∃ y ∈ A, g.supplier y = g.supplier x := ⟨x,hx,rfl⟩
  change φ (mark R x) = ψ _
  rw [show ψ (g.supplier x) = _ from dite_eq_left hs]
  exact g.restrict_colors A (fun x => φ (mark R x)) hφ _ hx _ hs.choose_spec.1 hs.choose_spec.2.symm

theorem color_price (φ : Part d b n → Part d b n) (hφ : g.agrees R (g.active A) φ) :
    ((fullTags R).image φ).card ≤ chargeCount R A g K + K.card := by
  obtain ⟨χ,he,hc⟩ := lift_color R A g φ hφ
  obtain ⟨f,hf,hw⟩ := link_labels K χ
  apply (hw _).trans
  apply Nat.add_le_add_right
  unfold fullTags
  rw [image_image,image_image]
  apply image_mono_map
  intro x y hxy
  have hz : (augmented g.graph).Reach (granted (tagSet R A) K) (terminal x) (terminal y) := by
    change terminal y ∈ markedClass R A g K x
    rw [hxy]
    exact .refl
  have hv : ∀ v, (augmented g.graph).Reach (granted (tagSet R A) K) (terminal x) v →
      f (χ (terminal x)) = f (χ v) := by
    intro v h
    induction h with
    | refl => rfl
    | snoc _ step ih =>
      apply ih.trans
      obtain ⟨e,hee,heq⟩ := step
      have hi : f (χ ((augmented g.graph).ends e).1) = f (χ ((augmented g.graph).ends e).2) := by
        cases e with
        | inl p => exact congrArg f (hc _ (is_on.mp hee))
        | inr p => exact hf _ (is_on.mp hee)
      rcases heq with hh|hh <;> rw [hh] at hi
      · exact hi
      exact hi.symm
  simpa only [he,Function.comp_apply] using hv _ hz

theorem penalty_rank :
    (fullTags R).card + (g.hubs (g.active A)).card ≤
      chargeCount R A g K + K.card + (g.active A).card := by
  obtain ⟨f,hf,hc⟩ := identify (g.active A) g.supplier (mark R)
  exact (hc _).trans (Nat.add_le_add_right (color_price R A g K f hf) _)

theorem penalty_active :
    (fullTags R).card ≤ chargeCount R A g K + K.card + (tags R (g.active A)).card := by
  let S := g.active A
  let f := fun z => if z ∈ tags R S then (none : Part d b n) else z
  have he : ∀ x ∈ S, f (mark R x) = none := by
    intro x hx
    by_cases hz : mark R x = none
    · simp [f,hz]
    exact ite_eq_left (mem_erase.mpr ⟨hz,mem_image_of_mem _ hx⟩)
  have hh := color_price R A g K f (fun x hx y hy _ => (he x hx).trans (he y hy).symm)
  have hl : fullTags R ⊆ (fullTags R).image f ∪ tags R S := by
    intro z hz
    by_cases ht : z ∈ tags R S
    · exact mem_union_right _ ht
    exact mem_union_left _ (mem_image.mpr ⟨_,hz,ite_eq_right ht⟩)
  exact (card_le_card hl).trans ((card_union_le ..).trans (Nat.add_le_add_right hh _))

end
end Exchange
