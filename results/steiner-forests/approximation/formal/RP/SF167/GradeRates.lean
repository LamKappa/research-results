import RP.SF167.WholeCaps
namespace R67.Price
noncomputable section
open Finset
open scoped Classical

namespace Stats
variable {b : Stats} {m : Mode} {k : Kind} {j : State} {x y s f : ℚ} {t : SlotType}

def allowance (m : Mode) : SlotType → ℚ :=
  vector 1 2 (if m = .lists then 1 else 2) 0

theorem rate_bound (hb : b.valid) (hs : 0 ≤ s) (hs' : s ≤ R) :
    0 ≤ b.rate k j s f m t ∧ b.rate k j s f m t ≤ allowance m t := by
  have h₁ : s ≤ 2 := hs'.trans (by norm_num [R,quoteCap])
  have h₂ : 0 ≤ b.flexUnit s ∧ b.flexUnit s ≤ 1 :=
    factor_range (mul_nonneg hs (nonnegative hb))
  have h₃ : 0 ≤ b.firstUnit (support k j s f) ∧ b.firstUnit (support k j s f) ≤ 1 :=
    factor_range (mul_nonneg (positive_support ..) (nonnegative hb))
  have hx := le_min hs zero_le_one
  have hy := min_le_right s 1
  cases m <;> simp only [rate] <;> (try split_ifs) <;> cases t <;>
    simp [allowance,vector]
  all_goals try constructor
  all_goals linarith only [hs,h₁,h₂.1,h₂.2,h₃.1,h₃.2,hx,hy]

theorem first_active (hb : b.valid) (hx : b.want k j s f .first) :
    flexible k j = true ∧ f<s := by
  have h₁ := (show b.one < b.gross (support k j s f) from hx).trans_le (min_le_left ..)
  by_cases ht : flexible k j
  · refine ⟨ht,?_⟩
    by_contra hn
    simp [support,ht,max_eq_left (sub_nonpos.mpr (le_of_not_gt hn))] at h₁
    exact h₁.not_ge hb.1
  simp [support,ht] at h₁
  exact (h₁.not_ge hb.1).elim

def debit (f : ℚ) (m : Mode) := if m = .first then f else 0

theorem value_bound (hb : b.valid) (hs : 0 ≤ s) (hx : b.want k j s f m) :
    b.value k j s f m + debit f m*b.total ≤ s*b.total := by
  cases m
  · change j=.A at hx
    subst j
    simp [debit,value,full]
    split
    · exact min_le_left ..
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hb
    have he := mul_le_mul_of_nonneg_right (min_le_left s 1) (add_nonneg h₀ h₂)
    unfold total
    linarith only [he,mul_nonneg hs h₃]
  · obtain ⟨h₁,h₂⟩ := first_active hb hx
    change b.one < b.gross (support k j s f) at hx
    have hi := min_le_left (support k j s f*b.total) (b.one+2*b.across+2*b.away)
    change b.gross _ ≤ _ at hi
    rw [value,lift,max_eq_right (sub_nonneg.mpr hx.le),debit,ite_eq_left rfl]
    have hdx : support k j s f=s-f := by rw [support,ite_eq_left h₁,max_eq_right (sub_nonneg.mpr h₂.le)]
    rw [hdx] at hi ⊢
    linarith only [hi]
  · exact False.elim hx

theorem active_bound (hb : b.valid) (hf : 0≤f) (hs : 0≤s) (hh : s ≤ R)
    (hx : b.want k j s f m) : p*b.value k j s f m ≤ b.total := by
  have hi := (le_add_of_nonneg_right (mul_nonneg
    (show 0≤debit f m by unfold debit;split <;> first | assumption | exact le_rfl) (nonnegative hb))).trans
    (value_bound hb hs hx)
  apply (mul_le_mul_of_nonneg_left hi p_pos.le).trans
  rw [←mul_assoc]
  exact mul_le_of_le_one_left (nonnegative hb) ((mul_le_mul_of_nonneg_left hh p_pos.le).trans caps.2.1.le)
end Stats
end
end R67.Price
