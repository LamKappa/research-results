import RP.Exchange.Supports
/-! Rank costs exactly one identification per spoke after the first at
each hub. The color obtained in this count is constant along actual walks. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section

theorem identify {I K C : Type} [DecidableEq K] [DecidableEq C]
    (A : Finset I) (k : I → K) (v : I → C) :
    ∃ φ : C → C,
      (∀ x ∈ A, ∀ y ∈ A, k x = k y → φ (v x) = φ (v y)) ∧
      ∀ P : Finset C, P.card + (A.image k).card ≤ (P.image φ).card + A.card := by
  induction A using Finset.induction_on with
  | empty => exact ⟨id, by simp⟩
  | @insert x A hx ih =>
    obtain ⟨f,hf,hc⟩ := ih
    by_cases h : k x ∈ A.image k
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      let a := f (v x)
      let b := f (v y)
      let g := fun c => if c = a then b else c
      have hg : g a = g b := by simp [g]
      have hs : ∀ z ∈ A, k z = k x → g (f (v z)) = g (f (v x)) := by
        intro z hz he'
        rw [hf z hz y hy (he'.trans he.symm)]
        exact hg.symm
      refine ⟨g ∘ f,?_,?_⟩
      · intro u hu w hw hk
        rcases mem_insert.mp hu with hux|hu' <;> rcases mem_insert.mp hw with hwx|hw'
        · rw [hux,hwx]
        · subst u; exact (hs _ hw' hk.symm).symm
        · subst w; exact hs _ hu' hk
        exact congrArg g (hf _ hu' _ hw' hk)
      · intro P
        have hl : P.image f ⊆ insert a (P.image (g ∘ f)) := by
          intro z hz
          obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
          by_cases hw' : f w = a
          · exact mem_insert.mpr (.inl hw')
          exact mem_insert.mpr (.inr (mem_image.mpr ⟨w,hw,ite_eq_right hw'⟩))
        have ht := (card_le_card hl).trans (card_insert_le ..)
        rw [image_insert,insert_eq_of_mem h,card_insert_of_notMem hx]
        have := hc P
        omega
    · refine ⟨f,?_,?_⟩
      · intro u hu w hw he
        rcases mem_insert.mp hu with hux|hu' <;> rcases mem_insert.mp hw with hwx|hw'
        · rw [hux,hwx]
        · subst u; exact (h (mem_image.mpr ⟨_,hw',he.symm⟩)).elim
        · subst w; exact (h (mem_image.mpr ⟨_,hu',he⟩)).elim
        exact hf _ hu' _ hw' he
      · intro P
        rw [image_insert,card_insert_of_notMem h,card_insert_of_notMem hx]
        have := hc P
        omega

variable {d b n : ℕ} (R : Finset (Old d b n)) (A : Finset (Leaf d b n))

def classes (f : Part d b n → Part d b n) := ((tags R A).image f).erase (f none)

theorem class_count (f : Part d b n → Part d b n) :
    ((insert none (tags R A)).image f).card = (classes R A f).card+1 := by
  rw [image_insert]
  symm
  rw [classes, ← card_insert_of_notMem (notMem_erase _ _),insert_erase_eq_insert]

namespace Diagram
variable (g : Diagram d b n)
def agrees (f : Part d b n → Part d b n) :=
  ∀ x ∈ A, ∀ y ∈ A, g.supplier x = g.supplier y → f (mark R x) = f (mark R y)

theorem collapse :
    ∃ f, g.agrees R A f ∧ (tags R A).card + (g.hubs A).card ≤
      A.card + (classes R A f).card := by
  obtain ⟨f,hf,hc⟩ := identify A g.supplier (mark R)
  refine ⟨f,hf,?_⟩
  specialize hc (insert none (tags R A))
  rw [card_insert_of_notMem (by simp [tags]), class_count] at hc
  unfold hubs
  omega

theorem no_marooned (hd : 2 ≤ d) (hf : Required g R A) :
    tags R univ = tags R (g.active A) := by
  let S := g.active A
  let f := fun u => if u ∈ tags R S then (none : Part d b n) else u
  have hf0 : ∀ x ∈ S, f (mark R x) = none := by
    intro x hx
    by_cases h : mark R x = none
    · simp [f,h]
    exact ite_eq_left (mem_erase.mpr ⟨h,mem_image_of_mem _ hx⟩)
  have hs := g.restrict_colors A (fun x => f (mark R x))
    (fun x hx y hy _ => (hf0 _ hx).trans (hf0 _ hy).symm)
  apply Subset.antisymm _ (erase_subset_erase _ (image_mono _ (subset_univ _)))
  intro z hz
  obtain ⟨hn,hu⟩ := mem_erase.mp hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  obtain ⟨y,he,hdiff⟩ := g.distinct_rail x hd
  have ht := g.colored f hs (hf ⟨x,y,rfl,rfl,he.symm⟩)
  by_contra hx
  change mark R x ∉ tags R S at hx
  unfold f at ht
  rw [ite_eq_right hx] at ht
  split at ht
  · exact hn ht
  cases hx' : mark R x with
  | none => exact hn hx'
  | some p =>
    have hy : mark R y = some p := ht.symm.trans hx'
    exact hdiff (congrArg Prod.fst ((mark_local R hy).1.symm.trans (mark_local R hx').1))

theorem class_edges (hd : 2 ≤ d) (hf : Required g R A)
    (f : Part d b n → Part d b n) (hc : g.agrees R (g.active A) f) :
    d*(classes R (g.active A) f).card ≤ (g.active A).card := by
  let S := g.active A
  let c := fun x => f (mark R x)
  have hp : ∀ x y, g.supplier x = g.supplier y → c x = c y :=
    fun x y h => g.colored f (g.restrict_colors A c hc) (hf ⟨x,y,rfl,rfl,h⟩)
  have he := g.no_marooned R A hd hf
  have local_count : ∀ u ∈ classes R S f, d ≤ (S.filter fun z => c z = u).card := by
    intro u hu
    obtain ⟨hn,hu'⟩ := mem_erase.mp hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_erase.mp hv).2
    let B := S.filter fun z => c z = c x
    have hall : (univ : Finset (Rail d)) ⊆ B.image (fun z => z.1.1) := by
      intro i _
      let t := g.contact (g.supplier x) i
      have hh : c t = c x := hp _ _ (g.supply ..)
      have ht : mark R t ≠ none := fun e => hn (hh.symm.trans (congrArg f e))
      have hmem : mark R t ∈ tags R S := he ▸ (show mark R t ∈ tags R univ from
        mem_erase.mpr ⟨ht,mem_image_of_mem _ (mem_univ _)⟩)
      obtain ⟨z,hz,heq⟩ := mem_image.mp (mem_erase.mp hmem).2
      have hsame : z.1 = t.1 := by
        cases ht' : mark R t with
        | none => exact (ht ht').elim
        | some p =>
          exact (mark_local R (heq.trans ht')).1.symm.trans (mark_local R ht').1
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,(congrArg f heq).trans hh⟩,
        congrArg Prod.fst hsame⟩
    simpa [B,Rail] using ((card_le_card hall).trans card_image_le)
  have hi := sum_le_sum local_count
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm,sum_card_fiberwise_eq_card_filter] at hi
  apply hi.trans
  apply card_le_card
  intro z hz
  simp only [mem_filter] at hz
  exact hz.1

end Diagram
end
end Exchange
