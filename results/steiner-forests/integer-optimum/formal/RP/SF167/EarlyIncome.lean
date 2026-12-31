import RP.SF167.EarlyChoice
namespace R67.Price
noncomputable section
open Finset
open scoped Classical

namespace Stats
variable {b : Stats} {k : Kind} {j : State} {t : Base} {s f l z v x : ℚ}
  {sh qa qb : Bool}

theorem from_tests (ha : 0 ≤ alert k s) (hb : b.valid) (he : early k j t v s s f sh qa qb l z) :
    0 ≤ b.ordinaryCost s v (-t.pay j f + alert k s)
      +(1-Q)*b.one+b.pitch k j t s qa+2*(omega₀-short)*b.away+
        b.stretch (support k j s f) l qb + z*(b.across+b.away-b.one-f*b.total) := by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := he
  obtain ⟨hs,ht,hu,hm⟩ := hb
  have h₅ := mul_le_mul_of_nonneg_right h₁ hs
  have h₆ := mul_le_mul_of_nonneg_right h₂ ht
  have h₇ := mul_le_mul_of_nonneg_right h₃ hu
  have h₈ := mul_le_mul_of_nonneg_right h₄ hm
  unfold ordinaryCost pitch stretch total
  linarith only [h₅,h₆,h₇,h₈,mul_nonneg ha ht,mul_nonneg ha hu,mul_nonneg ha hm]

theorem from_times (b : Stats) (h : times k j x sh l z) :
    l*(b.gross x-b.one)+z*(b.across+b.away-b.one-f*b.total) ≤
      β*b.lift x + short*(if sh then b.active k j f else b.lift x) := by
  obtain ⟨h₀,h₁,h₂,h₃,_,h₄⟩ := h
  have hl := (mul_le_mul_of_nonneg_left (le_max_right 0 (b.gross x-b.one)) h₀).trans
    (mul_le_mul_of_nonneg_right h₂ (le_max_left ..))
  have ht : 0 ≤ b.active k j f := by unfold active; split; exact le_max_left ..;exact le_rfl
  have hz : z*(b.across+b.away-b.one-f*b.total) ≤ (if sh then short else 0)*b.active k j f := by
    by_cases hq : flexible k j = true
    · refine (mul_le_mul_of_nonneg_left ?_ h₁).trans (mul_le_mul_of_nonneg_right h₃ ht)
      rw [active,ite_eq_left hq]
      exact le_max_right ..
    rw [h₄ (Bool.eq_false_iff.mpr hq),zero_mul]
    exact mul_nonneg (h₁.trans h₃) ht
  refine (add_le_add hl hz).trans_eq ?_
  unfold lift
  cases sh <;> simp
  ring

end Stats
end
end R67.Price
