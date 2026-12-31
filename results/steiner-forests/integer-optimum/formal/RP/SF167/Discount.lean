import RP.SF167.StableData
namespace R67.Split
noncomputable section
open Finset
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E T M R D : Finset I} {A B S Y : Finset V} {r x y : V} {i : I}
    {p d : V → ℚ} {w : I → ℚ} {t : ℚ}


def dropAll (p : V → ℚ) (t : ℚ) (x : V) : ℚ := p x - t

structure Discount (s : I → Finset V) (E M : Finset I) (A : Finset V)
    (p : V → ℚ) (w : I → ℚ) (r : V) (D : Finset I) (t : ℚ) : Prop
    extends Sturdy s E M A p w r where
  hr : r ∈ A
  traces : Traces s E D A
  time : 0 < t
  pe : ∀ x ∈ A, t ≤ p x
  we : ∀ i ∈ D, t ≤ w i
  tight : (∃ x ∈ A, p x = t) ∨ (∃ i ∈ D, w i = t)

theorem time_exists (h : Sturdy s E M A p w r) (hr : r ∈ A)
    (hd : Traces s E D A) : ∃ t, Discount s E M A p w r D t := by
  let Z := (A.image p) ∪ (D.image w)
  have hz : p r ∈ Z := mem_union_left _ (mem_image_of_mem _ hr)
  obtain ⟨t,ht,hmin⟩ := exists_min_image _ id (show Z.Nonempty from ⟨p r,hz⟩)
  refine ⟨t,h,hr,hd,?_,fun v hv => hmin _ (mem_union_left _ (mem_image_of_mem _ hv)),
    fun i hi => hmin _ (mem_union_right _ (mem_image_of_mem _ hi)),?_⟩
  · rcases mem_union.mp ht with ha|he
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      exact (h.prizes _ hv).1
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact h.positive _ (hd.sub hi)
  · exact (mem_union.mp ht).imp mem_image.mp mem_image.mp

namespace Discount

variable (h : Discount s E M A p w r D t)
include h
theorem pe' (x) (hx : x ∈ A) : 0 ≤ dropAll p t x := sub_nonneg.mpr (h.pe _ hx)
theorem we' (i) (hi : i ∈ E) : 0 ≤ cutPrice w t D i := by
  unfold cutPrice
  split
  · exact sub_nonneg.mpr (h.we _ ‹_›)
  · simpa using (h.positive _ hi).le

theorem decrease :
    (live A (dropAll p t)).card + (live E (cutPrice w t D)).card < A.card + E.card := by
  have hh := card_le_card (live_sub A (dropAll p t))
  have he := card_le_card (live_sub E (cutPrice w t D))
  rcases h.tight with ⟨x,hx,eq⟩|⟨i,hi,eq⟩
  · have h1 : live A (dropAll p t) ⊂ A := by
      apply (ssubset_iff_of_subset (live_sub _ _)).mpr
      exact ⟨x,hx,by simp [live,dropAll,eq]⟩
    have := card_lt_card h1
    omega
  · have h1 : live E (cutPrice w t D) ⊂ E := by
      apply (ssubset_iff_of_subset (live_sub _ _)).mpr
      exact ⟨i,h.traces.sub hi,by simp [live,cutPrice,hi,eq]⟩
    have := card_lt_card h1
    omega

theorem earlier (hb : B ⊆ A) :
    ∑ x ∈ B, p x = (∑ x ∈ B ∩ live A (dropAll p t), dropAll p t x) + (B.card:ℚ) * t := by
  rw [← sum_live (fun v hv => dead_zero h.pe' (hb hv))]
  simp [dropAll,sum_sub_distrib]

theorem marked_price {i : I} (hi : i ∈ M) :
    cutPrice w t D i = w i - t := by
  simp [cutPrice,h.traces.marked h.marked h.toSturdy.witness hi]

theorem bills :
    (∑ i ∈ E, w i) = (∑ i ∈ live E (cutPrice w t D), cutPrice w t D i) + (D.card:ℚ)*t ∧
    (∑ i ∈ M, w i) = (∑ i ∈ M ∩ live E (cutPrice w t D), cutPrice w t D i) + (M.card:ℚ)*t := by
  constructor
  · rw [price_sum w t D E, inter_eq_right.mpr h.traces.sub,sum_surviving h.we']
  · rw [price_sum w t D M, inter_eq_left.mpr (h.traces.marked h.marked h.toSturdy.witness),
      sum_live (fun _ hi => dead_zero h.we' (h.marked hi))]

end Discount

end
end R67.Split
