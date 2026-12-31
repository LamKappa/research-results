import RP.SF165.Ledger.Profit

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


def principal (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (s₀ : Mask D → ℚ) (i : Mask D) :=
  gross g P h s₀ i + nonSingle g F T i - more g F T i

namespace Round
include M

theorem capacity (J) :
    (stage a z J).y ≤ leftover (stage a z J) := by
  unfold leftover
  linarith only [(M.bounds J).total,(M.bounds J).y,show 2*Cfg.o ≤ Rate.C by decide +kernel]

theorem lead_min (hj : Rebate.Hold g P F h T J)
    (hi : finalMask g P F T J ∈ L.enabled) :
    let i := finalMask g P F T J
    let W := stage a z J
    (Cfg.a-Pricing.fraction g P h i*W.c)*g.publicTime P h i ≤
      balance a s₀ z J i + W.y*(gross g P h s₀ i + nonSingle g F T i) +
      Cfg.σ*g.publicTime P h i := by
  intro i W
  have hp : Rate.Paid (kind g P h s₀ i) (s₀ i) (Pricing.fraction g P h i)
      (missing L i) (z i) := M.paid_head hj
  have hm : missing L i = false := decide_eq_false (not_not.mpr hi)
  have hW : W = (z i).plan (realUse a i) := by simp only [W,i,stage,ite_eq_left hj]
  have hl :
      (Cfg.a-Pricing.fraction g P h i*W.c+(s₀ i-1)*W.x)*singleTime g F T i ≤
        (Rate.S (s₀ i) (z i).toBody+Cfg.σ)*singleTime g F T i := by
    rw [hW]
    cases he : realUse a i
    · simp only [no_one_time a he,mul_zero,le_refl]
    exact mul_le_mul_of_nonneg_right (hp.last_one hm) (single_nn ..)
  have hd := mul_le_mul_of_nonneg_right (hp.last_two hm (realUse a i)) (non_nn g F T i)
  rw [←hW] at hd
  have ht := congrArg (fun t => (Cfg.a-Pricing.fraction g P h i*W.c+(s₀ i-1)*W.x-Cfg.σ)*t)
    (two_parts a i)
  unfold balance activeTime gross
  unfold W at *
  linarith only [hl,hd,ht]

theorem lead_price (hj : Rebate.Hold g P F h T J)
    (h₀ : ∀ o ∈ timesOf g T (finalMask g P F T J),f o = finalRate a z J) :
    let i := finalMask g P F T J
    debit a L s₀ z J f i + total (timesOf g T i) (credit a z) ≤
      (stage a z J).y*principal g P F h T s₀ i := by
  intro i
  have he : total (timesOf g T i) f = finalRate a z J*g.publicTime P h i :=
    (total.eq (j':=fun _ => finalRate a z J) h₀).trans (total.amount a.clock _ _)
  have hx : total (timesOf g T i) f - leverage a z J i =
      (Cfg.a-Pricing.fraction g P h i*(stage a z J).c)*g.publicTime P h i := by
    rw [he,leverage,ite_eq_left (show i=finalMask g P F T J from rfl),scalePay,finalRate]
    unfold i
    ring
  have hz := mul_le_mul_of_nonneg_right (M.capacity J) (nonnegative_more (g:=g) (F:=F) (T:=T) i)
  have hw := g.public_nn P h i
  rw [debit_as,hx,principal]
  by_cases hi : i ∈ L.enabled
  · have hh := M.lead_min hj hi
    dsimp only at hh
    have hv := payrate (g:=g) (P:=P) (F:=F) (h:=h) (T:=T) L J i
    unfold i at *
    linarith only [hh,hz,hv,mul_nonneg (show 0≤Cfg.σ by decide +kernel) hw]
  have hs : stage a z J = Rate.idle := by
    have hm : missing L i=true := decide_eq_true hi
    have hp := (M.paid_head hj).absent hm (realUse a i)
    simp only [stage,ite_eq_left hj]
    exact hp
  have h₁ := M.value_min J (last_posted a.clock (Rebate.last a.clock hj))
  change -11*g.publicTime P h i ≤ balance a s₀ z J i at h₁
  have h₂ : (stage a z J).y=0 := by rw [hs];rfl
  have h₃ : (stage a z J).c=0 := by rw [hs];rfl
  rw [penalty,ite_eq_left (show exceptions g P F h T L J i from Or.inl hi),h₃,h₂]
  rw [h₂] at hz
  linarith only [h₁,hz,hw,mul_le_of_le_one_left hw (by decide +kernel : Cfg.a ≤ 1),
    mul_nonneg (show 0≤5*Cfg.σ by decide +kernel) hw]

end Round
end
end R65.Ledger
