import RP.SF165.Ledger.Estate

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
theorem norm_add (_a : Season.Scene g P F h Y T) (L : Supply.ListOf D)
    (J : Finset V) (i : Mask D) : 2*Cfg.σ*g.publicTime P h i ≤ penalty g P F h T L J i := by
  apply le_trans _ (payrate L J i)
  exact mul_le_mul_of_nonneg_right (by decide +kernel) (g.public_nn ..)

theorem actual_debt :
    due a R L s₀ z J c f i =
    total (timesOf g T i) f - leverage a z J i - balance a s₀ z J i -
      penalty g P F h T L J i + Cfg.σ*g.publicTime P h i -
      total (timesOf g T i) (raw a R z J c) - (stage a z J).rest*more g F T i -
      scaled a R s₀ z J c i := by
  rw [due,debit_as,received,Model.total_raw]
  ring

theorem actual_peer (hne : i ≠ finalMask g P F T J) :
    due a R L s₀ z J c f i =
    total (timesOf g T i) f - balance a s₀ z J i -
      penalty g P F h T L J i + Cfg.σ*g.publicTime P h i -
      total (timesOf g T i) (luck a R s₀ z J c) -
      ((stage a z J).U+(stage a z J).ell)*(g.publicTime P h i + nonSingle g F T i)/2 -
      (stage a z J).rest * more g F T i -
      (if c.inside (clip R i) then (stage a z J).z*gross g P h s₀ i else 0) := by
  rw [actual_debt,leverage,ite_eq_right hne,Model.total_luck,fromCap,scaled,Card.price]
  split <;> ring

variable [Fintype E] [QCode V] [QCode E] [QCode D] {Z : Finset (TrialID V E)}
   (M : Round a Z b key L s₀ τ z)
include M HJ
theorem head_surplus (h₀ : ∀ o ∈ timesOf g T (finalMask g P F T J),f o = finalRate a z J) :
    let i := finalMask g P F T J
    total (timesOf g T i) f - leverage a z J i - balance a s₀ z J i -
      penalty g P F h T L J i + Cfg.σ*g.publicTime P h i ≤
    (stage a z J).y*(gross g P h s₀ i+nonSingle g F T i) := by
  intro i
  have he : total (timesOf g T i) f = finalRate a z J*g.publicTime P h i :=
    (total.eq (j':=fun _ => finalRate a z J) h₀).trans (total.amount a.clock _ _)
  have hx : total (timesOf g T i) f - leverage a z J i =
      (Cfg.a-Pricing.fraction g P h i*(stage a z J).c)*g.publicTime P h i := by
    rw [he,leverage,ite_eq_left (show i=finalMask g P F T J from rfl),scalePay,finalRate]
    unfold i
    ring
  rw [hx]
  by_cases hi : i ∈ L.enabled
  · have hl := M.lead_min HJ hi
    dsimp only at hl
    unfold i at *
    linarith only [hl,norm_add a L J (finalMask g P F T J)]
  have hs : stage a z J = Rate.idle := by
    have hm : missing L i=true := decide_eq_true hi
    have hp := (M.paid_head HJ).absent hm (realUse a i)
    simp only [stage,ite_eq_left HJ]
    exact hp
  have h₁ : -11*g.publicTime P h i ≤ balance a s₀ z J i :=
    M.value_min J (last_posted a.clock (Rebate.last a.clock HJ))
  have h₂ : (stage a z J).y=0 := by rw [hs];rfl
  have h₃ : (stage a z J).c=0 := by rw [hs];rfl
  rw [penalty,ite_eq_left (show exceptions g P F h T L J i from Or.inl hi),h₃,h₂]
  have hw := g.public_nn P h i
  linarith only [h₁,hw,mul_le_of_le_one_left hw (by decide +kernel : Cfg.a ≤ 1),
    mul_nonneg (show 0≤Cfg.σ by decide +kernel) hw]

include W in
theorem head_net (h₀ : ∀ o ∈ timesOf g T (finalMask g P F T J),f o = finalRate a z J) :
    let i := finalMask g P F T J
    due a R L s₀ z J c f i ≤
      ((stage a z J).U+(stage a z J).ell)*gross g P h s₀ i +
      (stage a z J).rest * principal g P F h T s₀ i := by
  intro i
  let A := stage a z J
  have hh : (A.U+A.ell+A.z)*nonSingle g F T i ≤ total (timesOf g T i) (raw a R z J c) := by
    rw [nonSingle,←total.scale]
    exact total.le (fun o ho => W.funds.head o ho)
  have hx := head_surplus HJ M h₀
  dsimp only at hx
  unfold i
  rw [actual_debt,W.root_fee,principal]
  unfold A i at hh
  unfold Rate.Plan.rest
  linarith only [hx,hh]

end
end R65.Ledger
