import RP.SF165.Ledger.Totals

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

variable [Fintype E] [QCode V] [QCode E] [QCode D] {Z : Finset (TrialID V E)}
  (M : Round a Z b key L s₀ τ z)
  (B₀ : Multi a key L s₀ z Q p f)
  (H₀ : ∀ J,Sole a (N.names J) L s₀ τ z J (g₀ J))

open Supply.Period (earlyCash first wait_total exact_bill)

def publicCost (a : Season.Scene g P F h Y T) (R : Finset D)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (τ : ℚ) (z : Mask D → Rate.Action)
    (J : Finset V) :=
  first a J R s₀ z + wallet a J R s₀ L τ (activeTime a z J)

def premium (a : Season.Scene g P F h Y T) (L : Supply.ListOf D) (J : Finset V) :=
  tolerance a L J+10*dormant a L J+Cfg.σ*(∑ i ∈ young a J,g.publicTime P h i)

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem premium_total (a : Season.Scene g P F h Y T) (L : Supply.ListOf D) :
    (∑ J,premium a L J) ≤ (1000000*Cfg.ε+101*Cfg.σ)*g.bill F+110*Coverage.lost a L := by
  unfold premium
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,missing_sum]
  linarith only [tolerances a L,mul_le_mul_of_nonneg_left (exposure_cap a)
    (show 0≤Cfg.σ by decide +kernel)]

namespace Round
include M H₀
theorem group_cost (B : Rails.Schedule a p Supply.Grades.seats) (J : Finset V) :
    (∑ i ∈ exclusive g P F h J,total (timesOf g T i) (g₀ J)) +
      (∑ i ∈ g.labels P h,support a z J i) ≤
    (∑ i ∈ exclusive g P F h J,initial a key L s₀ z B.other i)+
      publicCost a (N.names J) L s₀ τ z J + adj a z J*(2*age g P F T J) + premium a L J := by
  have ht := (H₀ J).charge
  have hb := sum_le_sum (s:=a.pureWords J) fun _ hi => M.main_entry B hi
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum (a:=(10:ℚ))] at hb
  have he := sum_le_sum (s:=young a J) fun _ hi => M.youth B.other (N.names J) hi
  rw [sum_add_distrib,sum_neg_distrib,←mul_sum] at he
  have hy := yearly a J (N.names J) s₀ L z τ
  rw [private_split a J (initial a key L s₀ z B.other)]
  rw [sum_sub_distrib] at ht
  unfold premium publicCost dormant
  linarith only [ht,hb,he,hy]

theorem sole_total (B : Rails.Schedule a p Supply.Grades.seats) :
    (∑ J,∑ i ∈ exclusive g P F h J,total (timesOf g T i) (g₀ J)) +
      (∑ J,∑ i ∈ g.labels P h,support a z J i) ≤
    (∑ J,∑ i ∈ exclusive g P F h J,initial a key L s₀ z B.other i)+
      (∑ J,publicCost a (N.names J) L s₀ τ z J) + (∑ J,adj a z J*(2*age g P F T J)) +
      ∑ J,premium a L J := by
  simp only [←sum_add_distrib]
  exact sum_le_sum fun J _ => M.group_cost H₀ B J

end Round
end
end R65.Ledger
