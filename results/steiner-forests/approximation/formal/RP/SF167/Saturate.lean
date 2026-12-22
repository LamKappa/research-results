import RP.SF167.Traces
namespace R67.Split
noncomputable section
open Finset
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E T M R D : Finset I} {A B S Y : Finset V} {r x y : V} {i : I}
    {p d : V → ℚ} {w : I → ℚ} {t : ℚ}

/-- A discount is applied to one old edge for each distinct live split. -/
def cutPrice (w : I → ℚ) (t : ℚ) (D : Finset I) (i : I) : ℚ :=
  w i - if i ∈ D then t else 0

omit [DecidableEq V] in
theorem price_sum (w : I → ℚ) (t : ℚ) (D E : Finset I) :
    ∑ i ∈ E, w i = (∑ i ∈ E, cutPrice w t D i) + ((E ∩ D).card:ℚ)*t := by
  have he : E.filter (· ∈ D) = E ∩ D := by ext; simp
  simp only [cutPrice,sum_sub_distrib,← sum_filter,he,sum_const,nsmul_eq_mul]
  ring

structure Saturated (s : I → Finset V) (E R T D : Finset I) (A : Finset V) : Prop where
  sub : R ⊆ T
  small : T ⊆ E
  before : ∀ x ∈ A, ∀ y ∈ A, Same s R x y → Same s T x y
  few : ∀ B ⊆ A, Apart s T B → B.card ≤ (T ∩ D).card+1

theorem saturate (hn : Nested s E) (hd : Traces s E D A) (hr : R ⊆ E) :
    ∃ T, Saturated s E R T D A := by
  let H := D.filter fun i => side s A i ∈ R.image (side s A)
  let T := R ∪ H
  have h1 : R ⊆ T := subset_union_left
  have h2 : T ⊆ E := union_subset hr ((filter_subset _ _).trans hd.sub)
  have h3 : ∀ x ∈ A, ∀ y ∈ A, Same s R x y → Same s T x y := by
    intro x hx y hy he i hi
    rcases mem_union.mp hi with h|h
    · exact he _ h
    obtain ⟨j,hj,he'⟩ := mem_image.mp (mem_filter.mp h).2
    exact (side_eq he' hx).symm.trans ((he _ hj).trans (side_eq he' hy))
  refine ⟨T,h1,h2,h3,?_⟩
  intro B hb ha
  apply cells (hn.sub ((inter_subset_left (s₂ := D)).trans h2))
  intro x hx y hy hs
  apply ha _ hx _ hy
  apply h3 _ (hb hx) _ (hb hy)
  intro i hi
  obtain ⟨j,hj,he⟩ := hd.covers _ (hr hi)
  have hj' : j ∈ H := mem_filter.mpr ⟨hj,mem_image.mpr ⟨i,hi,he.symm⟩⟩
  have he' := hs _ (mem_inter.mpr ⟨mem_union_right R hj',hj⟩)
  exact (side_eq he (hb hx)).symm.trans (he'.trans (side_eq he (hb hy)))

omit [DecidableEq V] in
theorem Saturated.cost (h : Saturated s E R T D A)
    (hw : ∀ i ∈ E, 0 ≤ cutPrice w t D i) :
    (∑ i ∈ R, cutPrice w t D i) + ((T ∩ D).card:ℚ)*t ≤ ∑ i ∈ T, w i := by
  rw [price_sum w t D T]
  exact add_le_add_left (sum_le_sum_of_subset_of_nonneg h.sub fun i hi _ => hw _ (h.small hi)) _

omit [DecidableEq V] in
theorem Saturated.earlier (h : Saturated s E R T D A)
    (hs : S ⊆ A) (hb : B ⊆ A) (hu : Untouched s T S B) : Untouched s R S B :=
  ⟨fun _ hx _ hy hxy => hu.1 _ hx _ hy (h.before _ (hb hx) _ (hb hy) hxy),
    fun _ hx _ hy hxy => hu.2 _ hx _ hy (h.before _ (hb hx) _ (hs hy) hxy)⟩

theorem Saturated.both (h : Saturated s E R T D A)
    (hs : S ⊆ A) (hb : B ⊆ A) (ha : Apart s R S) (hu : Untouched s T S B) :
    S.card+B.card ≤ (T ∩ D).card+1 := by
  obtain ⟨hu',hd⟩ := (ha.more h.sub).union hu
  have hh := h.few _ (union_subset hs hb) hu'
  rwa [card_union_of_disjoint hd] at hh

end
end R67.Split
