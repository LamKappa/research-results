import RP.SF165.Ledger.Gather
import RP.SF165.Ledger.Matching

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


omit [Fintype E] [QCode D] [QCode E] [QCode V] in
theorem absent_change (he : exceptions g P F h T L J i ∨ c.inside (clip R i)) :
    change a R L s₀ J c i = 0 := by
  have h₁ : ¬routeB a R L s₀ J c i := fun h => he.elim h.1.2.1 h.1.2.2.1
  have h₂ : ¬reverseB a R L s₀ J c i := fun h =>
    he.elim (reverse_recipient h).2.1 (reverse_recipient h).2.2.1
  rw [change,ite_eq_right h₁,ite_eq_right h₂]

include W
omit [Fintype E] [QCode D] [QCode E] [QCode V] in
theorem saved_nonneg (hi : i ∈ otherBasic a J) :
    0 ≤ total (timesOf g T i) (luck a R s₀ z J c) :=
  total.nn (W.funds.positive i hi)

include M in
theorem tiny_net (hi : i ∈ otherBasic a J) (he : exceptions g P F h T L J i) :
    over a R L s₀ z J c (amount a R L s₀ z J c) i ≤
      (stage a z J).lam * change a R L s₀ J c i := by
  have hh := mem_erase.mp hi
  have h₀ := (mem_filter.mp hh.2).1
  have hv := g.public_nn P h i
  have heq : total (timesOf g T i) (amount a R L s₀ z J c) = 2*g.publicTime P h i := by
    rw [←total.amount a.clock]
    apply total.eq
    intro o ho
    rw [amount,offerAt,(mem_times.mp ho).2,ite_eq_right hh.1,ite_eq_left he]
  have hp : 0 ≤ (if c.inside (clip R i) then (stage a z J).z*gross g P h s₀ i else 0) := by
    split
    · exact mul_nonneg (M.bounds _).z (mul_nonneg (M.prices _ h₀).1 hv)
    exact le_rfl
  have hl : 0 ≤ unitPay g P F h T i + more g F T i := by
    rw [unitPay,sub_add_cancel]
    exact div_nonneg (add_nonneg hv (le_max_left ..)) (by norm_num)
  have ht := mul_nonneg (M.bounds J).rest hl
  have hw := mul_nonneg (add_nonneg (M.bounds J).U (M.bounds J).ell)
    (add_nonneg hv (non_nn g F T i))
  rw [over,actual_peer hh.1,heq,absent_change (Or.inl he),penalty,ite_eq_left he]
  linarith only [hp,ht,hw,hv,M.value_min J h₀,saved_nonneg W hi,
    mul_nonneg (by decide +kernel : 0 ≤ Cfg.σ) hv]

include HJ HP M in
theorem inner_net (hi : i ∈ otherBasic a J) (he : ¬exceptions g P F h T L J i)
    (hv : c.inside (clip R i)) :
    over a R L s₀ z J c (amount a R L s₀ z J c) i ≤
      (stage a z J).lam*change a R L s₀ J c i := by
  have hh := mem_erase.mp hi
  have h₀ := (mem_filter.mp hh.2).1
  have h₁ : i ∈ L.enabled := not_not.mp fun h => he (Or.inl h)
  have ht : total (timesOf g T i) (amount a R L s₀ z J c) =
      (stage a z J).half * total (timesOf g T i) (normalWeight g P F T J) := by
    rw [←total.scale]
    apply total.eq
    intro o ho
    simp only [amount,offerAt,(mem_times.mp ho).2,ite_eq_right hh.1,ite_eq_right he,
      ite_eq_left hv,normalWeight,mul_ite,mul_zero,mul_one]
  have hx := mul_le_mul_of_nonneg_left
    (ordinary_cap a h₀ (pure_avoids a.clock a.history HJ HP h₀ hh.1)) (M.bounds J).low
  apply le_trans (net_floor HJ HP M hi h₁)
  rw [absent_change (Or.inr hv),ht,priceAt]
  simp only [ite_eq_left hv]
  linarith only [hx,saved_nonneg W hi]

end
end R65.Ledger
