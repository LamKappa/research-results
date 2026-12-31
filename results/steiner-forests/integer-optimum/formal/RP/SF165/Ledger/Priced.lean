import RP.SF165.Ledger.Debits
import RP.SF165.Ledger.Money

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

def priceAt (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (R : Finset D) (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (c : Card D)
    (A : Rate.Plan) (i : Mask D) :=
  let f := Pricing.fraction g P h i
  if c.inside (clip R i) then f*A.half
  else invoice (kind g P h s₀ i) (s₀ i) f (freq g P F h T i) (earns g P h s₀ z i) A

def over (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (J : Finset V) (c : Card D)
    (f : Occ V E → ℚ) (i : Mask D) :=
  due a R L s₀ z J c f i - (stage a z J).rest * unitPay g P F h T i

variable [Fintype E] [QCode V] [QCode E] [QCode D] {Z : Finset (TrialID V E)}
  (M : Round a Z b key L s₀ τ z)
include HJ HP M

theorem chosen_role :
    ∃ k : Rate.Role, Rate.Permits k (stage a z J) ∧ k ≠ .ordinary := by
  refine ⟨_,M.permit HJ,?_⟩
  unfold Rate.Signal.role
  unfold Rebate.Fav at HP
  rw [kind_pr,ite_eq_left HP]
  split <;> decide

theorem value_floor (R : Finset D) (c : Card D)
    (hi : i ∈ g.labels P h) (hv : i ∈ L.enabled) :
    priceAt g P F h T R s₀ z c (stage a z J) i * g.publicTime P h i ≤
    balance a s₀ z J i + Cfg.σ*g.publicTime P h i +
      (if c.inside (clip R i) then (stage a z J).z*gross g P h s₀ i else 0) +
      (stage a z J).rest*(unitPay g P F h T i + more g F T i) +
      ((stage a z J).U+(stage a z J).ell)*(g.publicTime P h i+nonSingle g F T i)/2 := by
  obtain ⟨k,hk,hk'⟩ := chosen_role HJ HP M
  have hm : missing L i = false := decide_eq_false (not_not.mpr hv)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := on_total a hi
  have hp := (M.terms.money i hi).priority_pure hm hk hk' h₀ h₁
  rw [unit_eq a hi,sub_add_cancel]
  unfold priceAt balance gross activeTime
  dsimp only
  by_cases he : c.inside (clip R i)
  · rw [ite_eq_left he,ite_eq_left he]
    exact base_transfer (g.public_nn ..) h₂ h₃ hp (le_max_left ..)
  rw [ite_eq_right he,ite_eq_right he]
  have hh := base_transfer (g.public_nn ..) h₂ h₃ hp (le_max_right ..)
  unfold earns
  linarith only [hh]

theorem net_floor (hi : i ∈ otherBasic a J) (he : i ∈ L.enabled) :
    over a R L s₀ z J c f i ≤
      total (timesOf g T i) f-total (timesOf g T i) (luck a R s₀ z J c) -
        priceAt g P F h T R s₀ z c (stage a z J) i*g.publicTime P h i := by
  have ht := value_floor HJ HP M R c (mem_filter.mp (mem_erase.mp hi).2).1 he
  rw [over,actual_peer (mem_erase.mp hi).1]
  linarith only [ht,norm_add a L J i]

end
end R65.Ledger
