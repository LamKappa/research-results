import RP.SF165.Ledger.Payees
import RP.SF165.Public.Frame
import RP.SF165.Ledger.Grade
import RP.SF167.BriefLeak

namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset R65.Public R65.Public.Meter
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}

open R67.Era.Season
variable [prec : Season.Precision] {a : Season.Scene g P F h Y T}
    {i j : Mask D} {o : Occ V E}


def stub (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (r : Era V E) (J : Finset V) :=
  if Public.alone g P F J r ∧ ¬Rebate.Hold g P F h T J then 2*Cfg.a else 0

omit prec in
theorem stub_zero (h₀ : ¬Public.alone g P F J r ∨ Rebate.Hold g P F h T J) :
    stub g P F h T r J = 0 := by
  apply ite_eq_right
  exact fun ⟨hu,hv⟩ => h₀.elim (· hu) hv

omit prec in
theorem stub_nn (r : Era V E) (J : Finset V) : 0 ≤ stub g P F h T r J := by
  unfold stub
  split
  · exact (by decide +kernel : 0 ≤ 2*Cfg.a)
  · exact le_rfl

theorem stub_one (a : Season.Scene g P F h Y T) (J : Finset V) :
    (∑ t ∈ T,stub g P F h T t J*t.len) ≤ 2*Cfg.δ*age g P F T J := by
  have ha := mul_nonneg (show 0≤Cfg.δ by decide +kernel) (age_nn g P F T J)
  by_cases hs : lastAlone g P F T J ∧ ¬Rebate.Hold g P F h T J
  · have hh : g.publicTime P h (finalMask g P F T J)<Cfg.δ*age g P F T J :=
      lt_of_not_ge fun he => hs.2 ⟨hs.1,he⟩
    rw [use_time a.clock] at hh
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hh.le (by norm_num : (0:ℚ)≤2))
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ t.pos.le
    unfold stub
    split
    next h =>
      obtain ⟨U,hu⟩ := card_pos.mp (private_iff.mp h.1.1).1
      have hw : U ∈ showing g t (finalMask g P F T J) :=
        mem_filter.mpr ⟨(mem_filter.mp hu).1,terminal a.clock ht hu (oneAt a.clock ht h.1.1 hu) h.1.2⟩
      have hx : 1 ≤ events g t (finalMask g P F T J) := by
        unfold events
        exact_mod_cast (show 1 ≤ (showing g t (finalMask g P F T J)).card from
          card_pos.mpr ⟨U,hw⟩)
      exact mul_le_mul_of_nonneg_left ((by decide +kernel : Cfg.a ≤ 1).trans hx) (by norm_num)
    unfold events
    positivity
  have he : (∑ t ∈ T,stub g P F h T t J*t.len)=0 := by
    apply sum_eq_zero
    intro t ht
    rw [stub,ite_eq_right,zero_mul]
    exact fun h => hs ⟨⟨t,ht,h.1⟩,h.2⟩
  linarith only [he,ha]

def oversized (a : Season.Scene g P F h Y T) (r : Era V E) (J : Finset V) :=
  if a.cap J < Era.count g P F r J then (a.cap J:ℚ) else 0

theorem big_nn (a : Season.Scene g P F h Y T) (r : Era V E) (J : Finset V) :
    0 ≤ oversized a r J := by
  unfold oversized
  split <;> positivity

theorem big_budget (a : Season.Scene g P F h Y T) :
    (∑ t ∈ T, (∑ J,oversized a t J)*t.len) ≤ Season.tiny*g.bill F := by
  simp only [sum_mul,oversized,ite_mul,zero_mul]
  rw [sum_comm]
  exact a.small

theorem stub_budget (a : Season.Scene g P F h Y T) :
    (∑ t ∈ T, (∑ J,stub g P F h T t J)*t.len) ≤ Cfg.δ*g.bill F := by
  simp only [sum_mul]
  rw [sum_comm]
  have he := sum_le_sum (s:=univ) fun J _ => stub_one a J
  rw [←mul_sum] at he
  linarith only [he,mul_le_mul_of_nonneg_left (total_ages a.clock a.minimal a.history)
    (show 0≤Cfg.δ by decide +kernel)]

end
end R65.Ledger
