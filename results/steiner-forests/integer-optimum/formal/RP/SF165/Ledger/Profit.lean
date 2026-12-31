import RP.SF165.Ledger.Daily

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

/-- The row balance after the idle credit, and before the payments
earned by the one- or multi-bit measurements. -/
def balance (a : Season.Scene g P F h Y T) (s₀ : Mask D → ℚ)
    (z : Mask D → Rate.Action) (J : Finset V) (i : Mask D) :=
  Rate.S (s₀ i) (z i).toBody * singleTime g F T i +
  Rate.H (s₀ i) (z i).toBody * nonSingle g F T i +
  (stage a z J).x*(g.publicTime P h i + nonSingle g F T i) -
    activeTime a z J*gross g P h s₀ i

def leftover (P : Rate.Plan) := Rate.C-2*P.x

omit [Fintype E] [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem debit_as :
    debit a L s₀ z J f i =
      total (timesOf g T i) f-leverage a z J i -
      balance a s₀ z J i - penalty g P F h T L J i -
      (leftover (stage a z J)*more g F T i + total (timesOf g T i) (credit a z)) := by
  unfold debit balance ticket flatPrice leftover
  ring

namespace Round
include M
theorem spare (J) : 0 ≤ leftover (stage a z J) := by
  unfold leftover
  linarith only [(M.bounds J).cap,show 2*Cfg.o ≤ Rate.C by decide +kernel]

theorem cushion (J : Finset V) (i : Mask D) :
    0 ≤ leftover (stage a z J)*more g F T i + total (timesOf g T i) (credit a z) :=
  add_nonneg (mul_nonneg (M.spare _) (nonnegative_more _)) (total.nn fun _ _ => M.credit_positive _)

theorem head_price (hj : Rebate.Hold g P F h T J) :
    let H := finalMask g P F T J
    0 ≤ finalRate a z J ∧ finalRate a z J ≤ 1 ∧ H ∈ a.pureWords J := by
  intro H
  have hh := M.adjustment J
  unfold finalRate
  exact ⟨by linarith only [hh.1,show 0≤Cfg.a by decide +kernel],
    by linarith only [hh.2,show Cfg.a+Cfg.K ≤ 1 by decide +kernel],
    basic_last a (Rebate.last a.clock hj)⟩

theorem floor_price (hi : i ∈ g.labels P h) :
    -(9:ℚ) ≤ Rate.S (s₀ i) (z i).toBody ∧ -(9:ℚ) ≤ Rate.H (s₀ i) (z i).toBody := by
  have hu := M.terms.money _ hi
  have hs := (M.prices _ hi)
  have hv := M.v_positive hi
  have hq := hu.range.2.2.1
  have he := mul_le_mul hs.2 hq hv (show 0≤Cfg.R by decide +kernel)
  have hy : (z i).K ≤ 5 := hu.range.2.2.2.2.2.2.2.1
  unfold Rate.S Rate.H
  change -9 ≤ s₀ i - 1 + (Cfg.r-s₀ i)*(z i).v - (z i).K ∧
    -9 ≤ Cfg.w+s₀ i-s₀ i*(z i).v-(z i).K
  constructor <;> linarith only [hy,he,hs.1,mul_nonneg Cfg.r_pos.le hv,
    show Cfg.R*Cfg.vmax ≤ 3 by decide +kernel,show 0≤Cfg.w by decide +kernel]

theorem value_min (J : Finset V) (hi : i ∈ g.labels P h) :
    -11*g.publicTime P h i ≤ balance a s₀ z J i := by
  have hx := M.floor_price hi
  have h₀ := g.public_nn P h i
  have h₁ := non_nn g F T i
  have hy := M.time_range J
  have hc := mul_le_mul hy.2 (M.prices _ hi).2 (M.prices _ hi).1 (show 0≤Cfg.o by decide +kernel)
  have hu := hc.trans (by decide +kernel : Cfg.o*Cfg.R ≤ 2)
  unfold balance gross
  linarith only [mul_le_mul_of_nonneg_right hx.1 (single_nn g F T i),
    mul_le_mul_of_nonneg_right hx.2 h₁,
    mul_nonneg (M.bounds J).x (add_nonneg h₀ h₁),mul_le_mul_of_nonneg_right hu h₀,two_parts a i]

theorem short_rate (hi : i ∈ g.labels P h) (hx : exceptions g P F h T L J i)
    (hu : total (timesOf g T i) f-leverage a z J i ≤ 3*g.publicTime P h i) :
    debit a L s₀ z J f i ≤ 0 := by
  rw [debit_as,penalty,ite_eq_left hx]
  linarith only [hu,M.value_min J hi,M.cushion J i,g.public_nn P h i,
    mul_nonneg (show 0 ≤ 5*Cfg.σ by decide +kernel) (g.public_nn P h i)]

end Round
end
end R65.Ledger
