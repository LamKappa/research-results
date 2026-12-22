import RP.SF167.StableReturn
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

variable {X : Finset V}
variable (a : Prices s (live E (cutPrice w t D)) (M ∩ live E (cutPrice w t D))
      (live A (dropAll p t)) (dropAll p t) (cutPrice w t D) r X d)
include a


theorem backtrack : ∃ Y d, Prices s E M A p w r Y d := by
  have hx := a.winners.trans (live_sub _ _)
  obtain ⟨Y,hy,hxy,ha,hr⟩ := extend_transversal hx (a.distinct.more (live_sub _ _))
  have hzero (v) (hv : v ∉ Y) : award Y t d v = 0 := by
    simp [award,hv,a.absent v (fun he => hv (hxy he))]
  refine ⟨Y,award Y t d,hy,ha,?_,?_,hzero,?_,fun _ hs hn => h.charge a ha hy hs hn⟩
  · intro v hv
    have he : d v ≤ dropAll p t v := by
      by_cases hp : v ∈ live A (dropAll p t)
      · exact a.bound v hp
      · rw [a.absent v (fun h => hp (a.winners h))]
        exact h.pe' v hv
    unfold dropAll at he
    unfold award
    split <;> linarith only [he,h.time]
  · intro v
    unfold award
    split <;> linarith only [a.pos v,h.time]
  · have hc := h.traces.count h.compatible h.hr h.rooted
      (fun i hi => h.toSturdy.nontrivial hi) h.marked h.toSturdy.witness hr
    have hypos := hr _ h.hr
    have hy0 : 0 < Y.card := card_pos.mpr (by obtain ⟨x,h',_⟩ := hypos; exact ⟨x,h'⟩)
    have hc' : (D.card:ℚ)+M.card+2 ≤ 2*(Y.card:ℚ) := by
      exact_mod_cast (show D.card+M.card+2 ≤ 2*Y.card by omega)
    have hd (T : Finset V) (hs : X ⊆ T) : (∑ v ∈ T, d v) = ∑ v ∈ X, d v :=
      (sum_subset hs (fun v _ hv => a.absent v hv)).symm
    rw [h.bills.1,h.bills.2,← sum_subset hy (fun v _ => hzero v),sum_award (Subset.refl _),hd _ hxy]
    have hh := a.total
    rw [hd _ a.winners,dropAll] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hc' h.time.le]

end Discount

/-- Simultaneous old-tree discounts, once for all future requests.
The recursion is on the number of live prizes and positive edges. -/
theorem generate {E M : Finset I} {A : Finset V} {p : V → ℚ} {w : I → ℚ}
    (h : Sturdy s E M A p w r) :
    ∃ Y d, Prices s E M A p w r Y d := by
  by_cases hr : r ∈ A
  · obtain ⟨D,hd⟩ := trace_exists s E A
    obtain ⟨t,ht⟩ := time_exists h hr hd
    obtain ⟨Y,d,ha⟩ := generate ht.reduced
    exact ht.backtrack ha
  · obtain ⟨rfl,rfl,rfl,hz⟩ := h.noRoot hr
    refine ⟨∅,fun _ => 0,Subset.refl _,?_,?_,fun _ => le_rfl,fun _ _ => rfl,?_,?_⟩
    · simp [Apart]
    · simp
    · simp [hz]
    · intro S hs hn
      exact False.elim (not_nonempty_empty (Nonempty.mono hs hn))
termination_by A.card + E.card
decreasing_by exact ht.decrease

end
end R67.Split
