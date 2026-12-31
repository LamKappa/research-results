import RP.SF165.Ledger.Grade
import RP.SF167.ThinTransfer
import RP.SF165.Supply.Pouches

/-! A width-three elimination history is partitioned using the actual
precision of the searched grade. This is a comparison partition. -/

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season R67.Clusters Finset
open scoped Classical
open Supply.Grades (groups visits)
variable {X : Type} [Fintype X] [DecidableEq X] {L : X → ℚ} {s : ℚ}

theorem capSize (n : ℕ) : 10 ≤ Supply.Grades.length n :=
  (show 10 ≤ visits by unfold visits;decide).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem quota (n : ℕ) : quotaFor n ≤ groups n := by
  have h₀ : lengthOf n ≤ Supply.Grades.length n :=
    Nat.mul_le_mul_right _ (by unfold Sweep.visits periods visits;decide)
  exact (Nat.pow_le_pow_left h₀ _).trans (Nat.pow_le_pow_right
    ((show 0 < 10 by decide).trans_le (capSize n)) (Nat.add_le_add_right h₀ 1))

theorem variable_groups {R : X → X → Prop} (hr : Thin univ R) (hs : 0<s)
    (hl : ∀ x,0 ≤ L x) (hq : ∀ x,0<L x → s ≤ L x) (n : ℕ) :
    ∃ f,Tags univ (groups n) f ∧ ∃ e : X → ℚ,(∀ x,0≤e x) ∧
      (∀ x y,R x y → f x≠f y → min (L x) (L y) ≤ e x ∨ min (L x) (L y) ≤ e y) ∧
      (n:ℚ)*(∑ x,e x) ≤ 6*Cfg.ε*∑ x,L x := by
  let tune' : Precision := ⟨Supply.Grades.length n, capSize n⟩
  have hn : @Season.baseRank tune' = Supply.Grades.length n := rfl
  obtain ⟨f,hf,e,he,hg,ht⟩ := global_debit (tune:=tune') hr hs hl hq
  have hi : Season.limit=groups n := by
    unfold groups Season.limit Season.widePeriods
    rw [hn]
  have hh : (n:ℚ) * Season.tiny ≤ Cfg.ε := by
    rw [Season.tiny,one_div,← div_eq_mul_inv,div_le_iff₀ Season.positive_base,hn,
      Supply.Grades.length,Nat.cast_mul,←mul_assoc,mul_comm Cfg.ε,Supply.Grades.sweep_mass,one_mul]
    exact_mod_cast Nat.le_succ n
  refine ⟨f,hi ▸ hf,e,he,hg,?_⟩
  calc
    _ ≤ (n:ℚ)*(6*Season.tiny* ∑ x,L x) := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
    _ = 6*((n:ℚ)*Season.tiny)*(∑ x,L x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (by norm_num)) (sum_nonneg fun x _ => hl x)

end
end R65.Ledger
