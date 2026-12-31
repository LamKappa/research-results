import RP.SF165.Ledger.Pulse

namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset R65.Public R65.Public.Meter
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}


set_option maxHeartbeats 1000000 in
theorem charge_bound (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (ρ : D → ℕ) (b : Finset V → Stop.Crown V) (J : Finset V) (r : Era V E) :
    let t := bonus g P F T ρ b J r
    0 ≤ t ∧ t ≤ 2*Cfg.due ∧ t ≤ (heldAt r J:ℚ)*Cfg.rate ∧
      (heldAt r J ≤ 1 → t ≤ Cfg.doc) := by
  intro t
  have hm : min (3*Cfg.rate) (2*Cfg.due) = 2*Cfg.due := by decide +kernel
  have hx := Nat.cast_nonneg (α:=ℚ) (heldAt r J)
  unfold t bonus isX isEp isEa isH2 isH3
  rw [hm]
  by_cases hn : 2 ≤ heldAt r J
  · have hh := show (2:ℚ) ≤ heldAt r J by exact_mod_cast hn
    have h₁ : heldAt r J ≠ 1 := by omega
    have h₂ : ¬heldAt r J ≤ 1 := by omega
    have hv : live J 2 r := hn
    by_cases hu : hasU (b J) r
    · by_cases hk : Leads g P F ρ J r <;> by_cases ht : bare g P F T J r <;>
        norm_num [h₁,h₂,hv,hu,hk,ht,Cfg.rate,Cfg.due,Cfg.doc] <;> linarith
    · rcases hn.eq_or_lt with h|h
      · norm_num [hu,h.symm,Cfg.rate,Cfg.due]
      have h₃ : (3:ℚ) ≤ heldAt r J := by exact_mod_cast (show 3 ≤ heldAt r J from h)
      norm_num [hu,h₁,h₂,ne_of_gt h,show 3 ≤ heldAt r J from h,Cfg.rate,Cfg.due]
      linarith
  · have h₁ : ¬live J 2 r := hn
    have h₂ : ¬bare g P F T J r := fun he => hn he.1
    have he : heldAt r J=0 ∨ heldAt r J=1 := by omega
    rcases he with he|he <;> norm_num [h₁,h₂,he,Cfg.doc,Cfg.rate,Cfg.due]

theorem no_bonus (hn : heldAt r J = 0) :
    bonus g P F T ρ b J r = 0 := by
  obtain ⟨hx,_,ht,_⟩ := charge_bound g P F T ρ b J r
  rw [hn,Nat.cast_zero,zero_mul] at ht
  exact le_antisymm ht hx

variable (c : Public.Scene g P F h S m ρ Y T Z)
    (u : Public.Allocation g P F S m ρ T b)
include c u

theorem no_first (hr : r ∈ T) (hj : J ∈ g.parts (P ∪ F))
    (hJ : Leads g P F ρ J r) :
    bonus g P F T ρ b J r = 0 := by
  obtain ⟨h₂,ha⟩ := c.leading hr hJ (u.valid _ hj)
  simp [bonus,isX,isEp,isEa,isH2,isH3,hJ,ha,ne_of_gt (show 1 < heldAt r J from h₂)]

theorem held_rate (hr : r ∈ T) (hj : J ∈ g.parts (P ∪ F)) (hJ : Rebate.Hold g P F h T J) :
    bonus g P F T ρ b J r ≤ (heldAt r J:ℚ)*Cfg.doc := by
  by_cases hl : Leads g P F ρ J r
  · rw [no_first c u hr hj hl]
    exact mul_nonneg (Nat.cast_nonneg _) (by decide +kernel)
  by_cases he : live J 2 r
  · obtain ⟨_,_,ha,hb⟩ := secured_pair c u hr hJ hl hj he
    have ht : (2:ℚ) ≤ heldAt r J := by exact_mod_cast (show 2 ≤ heldAt r J from he)
    simp only [bonus,isX,isEp,isEa,isH2,isH3,he,ha,hb,hl,
      ne_of_gt (show 1<heldAt r J from he),not_false_eq_true,and_true,
      not_true_eq_false,and_false,ite_false,ite_true,zero_add,add_zero]
    exact mul_le_mul_of_nonneg_right ht (by decide +kernel)
  by_cases hn : heldAt r J = 0
  · rw [hn,no_bonus hn,Nat.cast_zero,zero_mul]
  have h₁ : heldAt r J = 1 := by unfold live at he; omega
  exact ((charge_bound ..).2.2.2 h₁.le).trans_eq (by rw [h₁,Nat.cast_one,one_mul])

end
end R65.Ledger
