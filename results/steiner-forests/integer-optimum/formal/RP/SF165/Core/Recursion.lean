import RP.SF165.Core.Drift
import RP.SF167.Deterministic
import RP.SF167.Automatic

/-! A finite witness list of actual purchases. The solver never takes costs of
unknown completions or a witness table as input. -/
namespace R65

open Finset Cfg
noncomputable section

def bins (M : ℕ) : ℕ := 10^8*M
abbrev Slot (M : ℕ) := Fin (bins M ^ 3)
def unitCost (M : ℕ) : ℚ := 1 / (bins M:ℚ)^2
def depth (M : ℕ) : ℕ := depthMul * M
def debit (M : ℕ) : ℚ := ν/(1+p*(bins M:ℚ))
def slack (M t : ℕ) := max 0 (2-r-(t:ℚ)*debit M)

theorem bins_pos {M : ℕ} (h : 0 < M) : 0 < (bins M:ℚ) := by
  have hp : 0 < bins M := Nat.mul_pos (by decide) h
  exact_mod_cast hp

theorem unit_nn (M : ℕ) : 0 ≤ unitCost M := by unfold unitCost; positivity
theorem slotSum {M : ℕ} (hm : 0 < M) : ∑ _ : Slot M, unitCost M = (bins M:ℚ) := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,unitCost]
  have h := bins_pos hm
  field_simp

theorem debit_pos (M : ℕ) : 0 < debit M :=
  div_pos ν_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p_pos.le (Nat.cast_nonneg _)))

theorem debit_mul (M : ℕ) : (1 + p*(bins M:ℚ))*debit M = ν :=
  mul_div_cancel₀ _ (ne_of_gt
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p_pos.le (Nat.cast_nonneg _))))

theorem margin {M : ℕ} (hm : 0 < M) : 2 - r ≤ (depth M : ℚ) * debit M := by
  unfold debit
  rw [← mul_div_assoc,le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg p_pos.le (Nat.cast_nonneg _)))]
  have one : 1 ≤ (M:ℚ) := by exact_mod_cast hm
  unfold depth bins
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  norm_num [p,r,ν,depthMul]
  linarith only [one]

theorem end_slack {M : ℕ} (hm : 0 < M) : slack M (depth M) = 0 :=
  max_eq_left (sub_nonpos.mpr (margin hm))

theorem initial_slack (M : ℕ) : r + slack M 0 = 2 := by norm_num [slack,r]
theorem slack_nn (M t : ℕ) : 0 ≤ slack M t := le_max_left _ _

theorem next_slack (M t : ℕ) :
    slack M t - slack M (t+1) ≤ debit M := by
  unfold slack
  rw [Nat.cast_succ, add_mul, one_mul]
  by_cases hl : 0 ≤ 2-r-(t:ℚ)*debit M
  · rw [max_eq_right hl]
    linarith only [le_max_right (0:ℚ) (2-r-((t:ℚ)*debit M+debit M))]
  rw [max_eq_left (le_of_not_ge hl)]
  exact (sub_nonpos.mpr (le_max_left ..)).trans (debit_pos _).le

structure Offer (E : Type) (M : ℕ) where
  stop : Finset E
  take : Slot M → Finset E

namespace Offer
open R67
variable {V E D : Type} [DecidableEq E] [Fintype E] (g : Net V E D)
   {M : ℕ} (P : Finset E) (q : Offer E M)

def inc (T : ℚ) :=
  ∑ j : R65.Slot M, unitCost M *
    (g.bill (q.take j) + Cfg.r*g.opt (P ∪ q.take j) - Cfg.r*T)

def Good : Prop :=
  g.completes P q.stop ∧
    g.bill q.stop + Cfg.weight * q.inc g P (g.opt P) ≤ (Cfg.r-ν) * g.opt P

theorem combine {Y : ℚ} {x : Exposure} {F : Finset E}
    (hs : g.completes P q.stop) (hy : 0 ≤ Y) (ht : g.bill F = g.opt P)
    (hp : Procurement Y (g.bill F) (q.inc g P (g.bill F)) x)
    (hz : R65.Clock.Evidence (2*Y) (g.bill F) (g.bill q.stop) x) :
    q.Good g P := by
  refine ⟨hs,?_⟩
  rw [← ht]
  exact uniform_drift hy (g.bill_nn F) hp hz

theorem upper (hq : q.Good g P) (hm : 0 < M) (t : ℕ) (v : ℚ)
    (hs : v ≤ g.bill q.stop)
    (hc : ∀ j, v ≤ g.bill (q.take j) + (Cfg.r+slack M t)*g.opt (P ∪ q.take j)) :
    v ≤ (Cfg.r+slack M (t+1))*g.opt P := by
  let T := g.opt P
  have ht : 0 ≤ T := g.opt_nonneg P
  have hs' := hq.2
  have le : (bins M : ℚ)*(v-Cfg.r*T-slack M t*T) ≤ q.inc g P T := by
    rw [← slotSum hm,sum_mul]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (unit_nn M)
    have hle : g.opt (P ∪ q.take j) ≤ T := g.opt_anti P (q.take j)
    linarith only [hc j,mul_le_mul_of_nonneg_left hle (slack_nn M t)]
  have hdebit : Cfg.weight * (bins M:ℚ)*(slack M t-slack M (t+1)) ≤ ν := by
    calc
      _ ≤ Cfg.weight * (bins M:ℚ)*debit M :=
        mul_le_mul_of_nonneg_left (next_slack M t) (mul_nonneg Cfg.weight_pos.le (bins_pos hm).le)
      _ ≤ (1+Cfg.p*(bins M:ℚ))*debit M := by
        have hw : Cfg.weight ≤ Cfg.p := by norm_num [Cfg.weight,Cfg.μ,Cfg.p]
        apply mul_le_mul_of_nonneg_right _ (debit_pos M).le
        linarith only [mul_le_mul_of_nonneg_right hw (bins_pos hm).le]
      _ = ν := debit_mul M
  have hw : 0 < 1+Cfg.weight*(bins M:ℚ) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg Cfg.weight_pos.le (bins_pos hm).le)
  apply le_of_mul_le_mul_left _ hw
  change g.bill q.stop + Cfg.weight*q.inc g P T ≤ (Cfg.r-ν)*T at hs'
  linarith only [hs,hs',mul_le_mul_of_nonneg_left le Cfg.weight_pos.le,
    mul_le_mul_of_nonneg_right hdebit ht,mul_nonneg (slack_nn M (t+1)) ht]

end Offer
end
end R65
