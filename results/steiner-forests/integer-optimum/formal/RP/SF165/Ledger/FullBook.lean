import RP.SF165.Ledger.InnerDesk
import RP.SF165.Ledger.Expo

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U J K C : Finset V} {i j : Mask D} {d : D} {e : E}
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

open R67.Guard (clip clip_eq)
open Supply.Pins.Measurement (uses core)
variable {B : Finset (Mask D)} {H : Mask D}

variable {c : Card D} {sp ask : Finset (Mask D)} {o' : Occ V E}

open R67.Era.Season.Scene.Brief (single_nn non_nn nonnegative_more no_one_time)
open Supply.Bias (faithful_basic)
variable {A : Finset (Finset V)}

open Supply.Bias (specials unitPay face benchmark skew skewSum)
variable (HJ : Rebate.Hold g P F h T J) (HP : Rebate.Fav g P F h T J)
   (W : Model a R L s₀ τ z J c)

variable [Fintype E] [QCode D] [QCode E] [QCode V] {Z : Finset (TrialID V E)}
  (M : Round a Z b key L s₀ τ z)

include HJ HP W M

theorem max_each (hi : i ∈ otherBasic a J) :
    over a R L s₀ z J c (amount a R L s₀ z J c) i ≤
      (stage a z J).lam*change a R L s₀ J c i := by
  by_cases he : exceptions g P F h T L J i
  · exact tiny_net W M hi he
  by_cases hv : c.inside (clip R i)
  · exact inner_net HJ HP W M hi he hv
  exact outside_net HJ HP W M hi he hv

theorem max_payout :
    (∑ i ∈ otherBasic a J,over a R L s₀ z J c (amount a R L s₀ z J c) i) ≤
      (stage a z J).lam/2*skewSum a J := by
  have h₁ := sum_le_sum fun i hi => max_each HJ HP W M (i:=i) hi
  rw [←mul_sum] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (changes a R L s₀ J c) (M.bounds J).lam
  exact h₁.trans (by linarith only [h₂])

omit W in
theorem full_book [Nonempty V] (N : Registers a)
    (W : Model a (N.names J) L s₀ τ z J c)
    (ok : Instant a (N.names J) L s₀ z J c) :
    Day a (N.names J) L s₀ τ z J (amount a (N.names J) L s₀ z J c) := by
  refine ⟨ok.nn,?_,fun h => (h HJ).elim,ok.marked,ok.covered,?_⟩
  · intro _ o _ ho
    rw [amount,offerAt,ho,ite_eq_left rfl]
  refine daily_net HJ HP M N W ?_ (max_payout HJ HP W M)
  intro o ho
  rw [amount,offerAt,(mem_times.mp ho).2,ite_eq_left rfl]

end
end R65.Ledger
