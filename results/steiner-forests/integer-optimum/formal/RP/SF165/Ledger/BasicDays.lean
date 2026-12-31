import RP.SF165.Ledger.Uniform
import RP.SF165.Ledger.StandardPrice
import RP.SF165.Ledger.High
import RP.SF165.Ledger.Warrant

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ w : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}

open R67.Era.Season.Scene.Brief (realUse one_floor singleTime nonSingle more two_parts young
  exclusive waiting withinOwners switchable stranded mixed position_exclusive width_positive)
open Supply.Pins (span span_time span_one fullDues wallet later live)
variable {key : Mask D → D} {z : Mask D → Rate.Action} {Q : Partition V}
    {N : Registers a} {f n : Occ V E → ℚ} {R : Finset D}

variable {g₀ : Finset V → Occ V E → ℚ}

open Supply.Period (limitPrice vacant vacant_cost vacant_timely vacant_fee)
open Supply.Pins (timelyOnly Held)

open R67.Era.Season.Scene.Brief (normalWeight ordinary_cap otherBasic normal_nn)

open R67.Era.Season.Scene.Brief (single_nn non_nn nonnegative_more no_one_time)
variable [Fintype E] [QCode V] [QCode E] [QCode D] {Z : Finset (TrialID V E)}
  (M : Round a Z b key L s₀ τ z)


namespace Round
include M
theorem uncovered_day (hj : ¬Rebate.Hold g P F h T J) (R : Finset D) :
    Day a R L s₀ τ z J (fun _ => Rate.pureBase) := by
  have hy : (stage a z J).y=0 := by simp only [stage,ite_eq_right hj];rfl
  refine ⟨fun _ _ _ => by decide +kernel,fun he => (hj he).elim,fun _ _ _ _ => le_rfl,
    fun _ _ _ _ _ h => (hj h.2).elim,fun _ _ h => (hj h.2).elim,?_⟩
  rw [M.zero_saved hy,hy,zero_mul,add_zero]
  exact sum_nonpos fun _ hi => M.idle_debit hj hi

theorem plain_day (hj : Rebate.Hold g P F h T J) (hf : ¬Rebate.Fav g P F h T J)
    (N : Registers a) : Day a (N.names J) L s₀ τ z J (uniform a z J) := by
  have ho : Pricing.priority g P h (finalMask g P F T J)=false := Bool.eq_false_iff.mpr hf
  have hy := (M.ordinary hj ho).ordinary.1
  apply M.plain_ok hj
  rw [M.zero_saved hy,hy,zero_mul,add_zero]
  apply sum_nonpos
  intro i hi
  by_cases he : i=finalMask g P F T J
  · subst i
    have hx := M.lead_price (f:=uniform a z J) hj (fun o ho => full_rate (mem_times.mp ho).2)
    dsimp only at hx
    rw [hy,zero_mul] at hx
    exact le_trans (le_add_of_nonneg_right (total.nn fun o _ => M.credit_positive o)) hx
  have ht : i ∈ otherBasic a J := mem_erase.mpr ⟨he,hi⟩
  exact M.plain_debit hj ho ht (uniform_avg ht).le

variable [Nonempty V]
theorem sole (N : Registers a) (J : Finset V)
    (more : Rebate.Hold g P F h T J → Rebate.Fav g P F h T J →
      ∃ f,Day a (N.names J) L s₀ τ z J f) :
    ∃ f,Sole a (N.names J) L s₀ τ z J f := by
  by_cases hj : Rebate.Hold g P F h T J
  · by_cases hf : Rebate.Fav g P F h T J
    · obtain ⟨f,hf⟩ := more hj hf
      exact ⟨_,settle_day M hf⟩
    exact ⟨_,settle_day M (M.plain_day hj hf N)⟩
  exact ⟨_,settle_day M (N:=N) (M.uncovered_day hj _)⟩
end Round
end
end R65.Ledger
