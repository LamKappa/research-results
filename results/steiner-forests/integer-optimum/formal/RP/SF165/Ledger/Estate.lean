import RP.SF165.Ledger.Trader
import RP.SF165.Supply.Bias.Final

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

def received (a : Season.Scene g P F h Y T) (R : Finset D)
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (J : Finset V) (c : Card D) (i : Mask D) :=
  scaled a R s₀ z J c i + total (timesOf g T i) (ash a R z J c)

def due (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (J : Finset V) (c : Card D)
    (f : Occ V E → ℚ) (i : Mask D) :=
  debit a L s₀ z J f i - received a R s₀ z J c i

def selection (a : Season.Scene g P F h Y T) (J : Finset V) (n : Occ V E → ℚ) :=
  total (book g T) fun o => if special a J o then n o else 0

omit [DecidableEq D] in
theorem reindex (a : Season.Scene g P F h Y T) (J : Finset V) (n : Occ V E → ℚ) :
    total (book g T) (fun o => if offered a J o then n o else 0) =
      (∑ i ∈ a.pureWords J,total (timesOf g T i) n) + selection a J n := by
  rw [tag_mass a.clock (a.pureWords J) (filter_subset ..),selection,←total.add]
  apply total.eq
  intro o _
  by_cases hs : special a J o
  · simp only [offered,hs,or_true,ite_true,Supply.Bias.no_mix hs,ite_false,zero_add]
  simp only [offered,hs,or_false,ite_false,add_zero]

omit [DecidableEq D] in
theorem special_time (a : Season.Scene g P F h Y T)
    (z : Mask D → Rate.Action) (J : Finset V) :
    total (book g T) (specialPay a z J) = saved (stage a z J) * specials a J := by
  rw [specials,←total.scale]
  exact total.eq fun o _ => by simp only [specialPay,mul_ite,mul_one,mul_zero]

namespace Model
include W

theorem inside : c.inside (clip R (finalMask g P F T J)) := by
  rcases W.diagram with h|h
  · exact h.2.1 _
  exact h.2.2.root

theorem root_fee :
    scaled a R s₀ z J c (finalMask g P F T J) =
      (stage a z J).z*gross g P h s₀ (finalMask g P F T J) := by
  rw [scaled,Card.price,ite_eq_left W.inside,mul_one]

theorem stable {i j : Mask D} (he : i+j=finalMask g P F T J) :
    c.inside (clip R i) ↔ c.inside (clip R j) := by
  rcases W.diagram with h|h
  · exact iff_of_true (h.2.1 _) (h.2.1 _)
  exact h.2.2.stable _ _ (by rw [←map_add,he])

theorem premium_credit :
    ((stage a z J).U+(stage a z J).ell)/2 * specials a J ≤
      selection a J (ash a R z J c) := by
  rw [selection,specials,←total.scale]
  apply total.le
  intro o ho
  by_cases hs : special a J o
  · rw [ite_eq_left hs,ite_eq_left hs,mul_one]
    exact W.funds.special_bound _ ho hs
  simp only [hs,ite_false,mul_zero,le_refl]

theorem cap :
    (∑ i ∈ a.pureWords J,received a R s₀ z J c i) +
    ((stage a z J).U+(stage a z J).ell)*gross g P h s₀ (finalMask g P F T J) +
    ((stage a z J).U+(stage a z J).ell)/2 * specials a J ≤
      ((stage a z J).U+(stage a z J).ell+(stage a z J).z)*limitPrice a J R s₀ L τ z := by
  have hx := W.payable
  unfold Margin at hx
  dsimp only at hx
  rw [reindex] at hx
  unfold received
  rw [sum_add_distrib]
  linarith only [hx,W.premium_credit]

omit W in
theorem total_raw (i : Mask D) :
    total (timesOf g T i) (raw a R z J c) =
      total (timesOf g T i) (ash a R z J c) + total (timesOf g T i) (credit a z) +
      (leftover (stage a z J)-(stage a z J).rest)*more g F T i + Cfg.σ*g.publicTime P h i := by
  unfold raw
  rw [total.add,total.add,total.add,total.scale,total.amount a.clock]
  rfl

omit W in
theorem total_luck (i : Mask D) :
    total (timesOf g T i) (luck a R s₀ z J c) =
    total (timesOf g T i) (raw a R z J c) -
     ((stage a z J).U+(stage a z J).ell) * (g.publicTime P h i+nonSingle g F T i) / 2 +
       fromCap a R s₀ z J c i := by
  let u := ((stage a z J).U+(stage a z J).ell)/2
  let p := if c.inside (clip R i) then 0 else (stage a z J).z*c.row (clip R i)*s₀ i
  have ht : total (timesOf g T i) (luck a R s₀ z J c) =
      total (timesOf g T i) (fun o => raw a R z J c o - u*(1+multiple g F o) + p) := by
    apply total.eq
    intro o ho
    simp only [luck,(mem_times.mp ho).2,u,p]
    ring
  rw [ht,total.add,total.sub,total.scale,total.add,total.amount a.clock,total.amount a.clock]
  rw [show total (timesOf g T i) (multiple g F) = nonSingle g F T i from rfl]
  unfold u p fromCap scaled Card.price gross
  split <;> ring

end Model
end
end R65.Ledger
