import RP.SF165.Ledger.Priced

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


omit [DecidableEq D] in
theorem saved_identity (a : Season.Scene g P F h Y T) (J : Finset V) (z : Mask D → Rate.Action) :
    saved (stage a z J) =
      (stage a z J).rest/4 + ((stage a z J).U+(stage a z J).ell)/2 := by
  unfold saved Rate.Plan.rest
  ring

omit [DecidableEq D] in
theorem benchmark_exact (a : Season.Scene g P F h Y T) (J : Finset V) (s₀ : Mask D → ℚ) :
    benchmark a J s₀ =
     principal g P F h T s₀ (finalMask g P F T J) +
      (∑ i ∈ otherBasic a J,unitPay g P F h T i) + specials a J/4 := rfl

variable [Fintype E] [QCode V] [QCode E] [QCode D] {Z : Finset (TrialID V E)}
  (M : Round a Z b key L s₀ τ z)

include HJ W M in
theorem public_ledger
    (h₀ : ∀ o ∈ timesOf g T (finalMask g P F T J),f o = finalRate a z J)
    (h₁ : (∑ i ∈ otherBasic a J,over a R L s₀ z J c f i) ≤ (stage a z J).lam/2*skewSum a J) :
    (∑ i ∈ a.pureWords J,due a R L s₀ z J c f i) ≤
      ((stage a z J).U+(stage a z J).ell)*gross g P h s₀ (finalMask g P F T J) +
      (stage a z J).rest*(principal g P F h T s₀ (finalMask g P F T J) +
        ∑ i ∈ otherBasic a J,unitPay g P F h T i) + (stage a z J).lam/2*skewSum a J := by
  have hv := head_net HJ W M h₀
  dsimp only at hv
  unfold over at h₁
  rw [sum_sub_distrib,←mul_sum] at h₁
  rw [←add_sum_erase _ _ (basic_last a (Rebate.last a.clock HJ))]
  unfold otherBasic at *
  linarith only [h₁,hv]

include HJ HP M in
theorem daily_net [Nonempty V] (N : Registers a) (W : Model a (N.names J) L s₀ τ z J c)
    (h₀ : ∀ o ∈ timesOf g T (finalMask g P F T J),f o = finalRate a z J)
    (h₁ : (∑ i ∈ otherBasic a J,over a (N.names J) L s₀ z J c f i) ≤
      (stage a z J).lam/2*skewSum a J) :
    (∑ i ∈ a.pureWords J,debit a L s₀ z J f i) + total (book g T) (specialPay a z J) ≤
      (stage a z J).y*limitPrice a J (N.names J) s₀ L τ z := by
  have h₂ := public_ledger HJ W M h₀ h₁
  have ht := Supply.Bias.collect M N HJ HP
  have hw := W.cap
  rw [benchmark_exact] at ht
  unfold due at h₂
  rw [sum_sub_distrib] at h₂
  rw [special_time,saved_identity]
  unfold Rate.Plan.rest at *
  linarith only [h₂,ht,hw]

end
end R65.Ledger
