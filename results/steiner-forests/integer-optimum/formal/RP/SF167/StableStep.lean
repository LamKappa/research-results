import RP.SF167.Discount
namespace R67.Split
noncomputable section
open Finset
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E T M R D : Finset I} {A B S Y : Finset V} {r x y : V} {i : I}
    {p d : V → ℚ} {w : I → ℚ} {t : ℚ}

namespace Discount
variable (h : Discount s E M A p w r D t)
include h

/-- A valid deletion inequality before the event pays for every deletion
after it, even if the deleted edges miss all chosen representatives. -/
theorem reduced :
    Sturdy s (live E (cutPrice w t D)) (M ∩ live E (cutPrice w t D))
      (live A (dropAll p t)) (dropAll p t) (cutPrice w t D) r := by
  have he := live_sub E (cutPrice w t D)
  refine ⟨h.compatible.sub he,?_,fun i hi => h.rooted _ (he hi),
    ?_,fun i hi => (mem_filter.mp hi).2,inter_subset_right,?_,?_⟩
  · by_cases hr : r ∈ live A (dropAll p t)
    · exact Or.inl hr
    · exact Or.inr (dead_zero h.pe' h.hr hr)
  · intro v hv
    exact ⟨(mem_filter.mp hv).2,
      by unfold dropAll; linarith only [(h.prizes _ (mem_filter.mp hv).1).2]⟩
  · intro i hi
    obtain ⟨hm,hi'⟩ := mem_inter.mp hi
    obtain ⟨x,hx,y,hy,h1,h2,h3⟩ := h.pair _ hm
    have hw := (mem_filter.mp hi').2
    rw [h.marked_price hm] at hw ⊢
    have hp (v : V) (hv : v ∈ A) (h' : w i ≤ p v) :
        v ∈ live A (dropAll p t) ∧ w i - t ≤ dropAll p t v := by
      have hp : w i - t ≤ dropAll p t v := by unfold dropAll; linarith only [h']
      exact ⟨mem_filter.mpr ⟨hv,hw.trans_le hp⟩,hp⟩
    refine ⟨x,(hp _ hx h2).1,y,(hp _ hy h3).1,⟨h1.1,h1.2.1,h1.2.2.sub ?_⟩,
      (hp _ hx h2).2,(hp _ hy h3).2⟩
    exact fun _ hj => mem_erase.mpr ⟨(mem_erase.mp hj).1,he (mem_erase.mp hj).2⟩
  · intro R hr
    obtain ⟨T,ht⟩ := saturate h.compatible h.traces (hr.trans he)
    obtain ⟨B,hb,ha,hw⟩ := h.stable _ ht.small
    refine ⟨B ∩ live A (dropAll p t),inter_subset_right,?_,?_⟩
    · intro x hx y hy hxy
      have hx' := (mem_inter.mp hx).1
      have hy' := (mem_inter.mp hy).1
      exact ha _ hx' _ hy' (ht.before _ (hb hx') _ (hb hy') hxy)
    · have hh : (B.card:ℚ) ≤ ((T ∩ D).card:ℚ)+1 := by exact_mod_cast ht.few _ hb ha
      rw [h.earlier hb] at hw
      unfold dropAll at *
      linarith only [hw,ht.cost h.we',mul_le_mul_of_nonneg_right hh h.time.le]

end Discount
end
end R67.Split
