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


namespace Round
include M

theorem normal_check (hi : i ∈ g.labels P h) {v : ℚ}
    (hy : (stage a z J).y = 0)
    (h₁ : v+(s₀ i-1)*(stage a z J).x ≤ Rate.S (s₀ i) (z i).toBody + Cfg.σ)
    (h₂ : v+(s₀ i-2)*(stage a z J).x ≤ Rate.H (s₀ i) (z i).toBody + Cfg.σ)
    (hv : total (timesOf g T i) f-leverage a z J i ≤ v*g.publicTime P h i) :
    debit a L s₀ z J f i ≤ 0 := by
  have hx := mul_le_mul_of_nonneg_right h₁ (single_nn g F T i)
  have hh := mul_le_mul_of_nonneg_right h₂ (non_nn g F T i)
  have he := two_parts a i
  have hp := payrate (g:=g) (P:=P) (F:=F) (h:=h) (T:=T) L J i
  rw [debit_as,balance,activeTime,hy,add_zero,gross]
  linarith only [hx,hh,hv,hp,M.cushion J i,
    congrArg (fun t => (v+(s₀ i-1)*(stage a z J).x-Cfg.σ)*t) he,
    mul_nonneg (by decide +kernel : 0≤Cfg.σ) (Net.exposure_iff.mpr hi).le]

theorem idle_debit (hj : ¬Rebate.Hold g P F h T J) (hi : i ∈ a.pureWords J) :
    debit a L s₀ z J (fun _ => Rate.pureBase) i ≤ 0 := by
  have h₁ := (mem_filter.mp hi).1
  have he : leverage a z J i = 0 := by
    simp only [leverage,(adjust_off (a:=a) (z:=z) hj).2,zero_mul,ite_self]
  have hp : total (timesOf g T i) (fun _ => Rate.pureBase) - leverage a z J i =
      Rate.pureBase*g.publicTime P h i := by rw [total.amount a.clock,he,sub_zero]
  have hm := M.terms.money _ h₁
  by_cases hx : i ∈ L.enabled
  · have h₀ : missing L i = false := decide_eq_false (not_not.mpr hx)
    have hs : stage a z J = offPlan := by simp only [stage,ite_eq_right hj]
    apply M.normal_check h₁ _ _ _ hp.le
    · rw [hs];exact rfl
    · rw [hs]
      exact hm.basic_pure h₀ false
    · rw [hs]
      exact hm.basic_pure h₀ true
  exact M.short_rate h₁ (Or.inl hx) (hp.trans_le
    (mul_le_mul_of_nonneg_right (by decide +kernel : Rate.pureBase≤3) (g.public_nn ..)))

theorem plain_debit (hj : Rebate.Hold g P F h T J)
    (ho : Pricing.priority g P h (finalMask g P F T J)=false) (hi : i ∈ otherBasic a J)
    (hf : total (timesOf g T i) f ≤ ((Cfg.a+adj a z J)/2)*
      total (timesOf g T i) (normalWeight g P F T J)) :
    debit a L s₀ z J f i ≤ 0 := by
  have hn := (mem_erase.mp hi).1
  have hh := (mem_filter.mp (mem_erase.mp hi).2).1
  have he : leverage a z J i=0 := ite_eq_right hn
  have hm := M.ordinary hj ho
  have hc := hm.ordinary.2
  have ht : total (timesOf g T i) (normalWeight g P F T J) ≤ g.publicTime P h i := by
    rw [←one_mul (g.publicTime P h i),←total.amount a.clock]
    exact total.le fun _ _ => (normal_nn ..).2
  have h₀ : 0 ≤ Cfg.a+adj a z J := (M.head_price hj).1
  have hv : total (timesOf g T i) f-leverage a z J i ≤
      ((Cfg.a+Pricing.fraction g P h i*(stage a z J).c)/2)*g.publicTime P h i := by
    rw [he,sub_zero]
    apply hf.trans
    by_cases hx : ∃ d,i d≠0 ∧ finalMask g P F T J d≠0
    · obtain ⟨d,hd,hd'⟩ := hx
      have hl := Brief.touched_clock (a:=a) (classical_hold hj) ho hi hd hd'
      refine le_trans (mul_le_mul_of_nonneg_left ht (div_nonneg h₀ (by norm_num))) ?_
      apply mul_le_mul_of_nonneg_right _ (g.public_nn ..)
      unfold adj
      linarith only [mul_le_mul_of_nonneg_left hl hc]
    · have hl := ordinary_cap (J:=J) a hh (fun _ d hd => not_ne_iff.mp fun h => hx ⟨d,hd,h⟩)
      refine le_trans (mul_le_mul_of_nonneg_left hl (div_nonneg h₀ (by norm_num))) ?_
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (g.public_nn ..)
      obtain ⟨h₁,h₂,_⟩ := Pricing.exposure_fraction a.history hh
      linarith only [mul_le_mul_of_nonneg_right (M.adjustment J).2.1 h₁,
        mul_le_of_le_one_right (by decide +kernel : 0 ≤ Cfg.a) h₂]
  by_cases hx : i ∈ L.enabled
  · have h₁ : missing L i=false := decide_eq_false (not_not.mpr hx)
    apply M.normal_check hh hm.ordinary.1 _ _ hv
    · exact (M.terms.money _ hh).ordinary_pure h₁ false hm
    exact (M.terms.money _ hh).ordinary_pure h₁ true hm
  have hx' := mul_le_of_le_one_left hc (Pricing.exposure_fraction a.history hh).2.1
  apply M.short_rate hh (Or.inl hx)
  exact hv.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hx',(M.bounds J).upper,show Cfg.a+Cfg.K ≤ 1 by decide +kernel])
    (g.public_nn ..))

end Round
end
end R65.Ledger
