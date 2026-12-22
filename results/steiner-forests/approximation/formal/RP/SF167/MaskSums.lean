import RP.SF167.CoinReadout
namespace R67.Era
open Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {i j : Mask D} {J K U W : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}

variable [DecidableEq D] {L : Finset (Occ V E)} {m : Mask D}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem total_avg (f : Mask D → Occ V E → ℚ) :
    (fair D).avg (fun u => total L (f u)) =
    total L (fun b => (fair D).avg (fun u => f u b)) := by
  unfold total
  rw [Mass.sums]
  refine sum_congr rfl fun b _ => ?_
  simp only [Mass.avg,sum_mul,mul_assoc]

def expectedAt (n : ℕ) (x : ℚ) := if n=1 then 1-x else x
def oddPay (n : ℕ) (x : ℚ) := if n≤2 then expectedAt n x else 0

omit [DecidableEq D] in
theorem odd_range (i u : Mask D) : 0 ≤ oddVal i u ∧ oddVal i u ≤ 1 := by
  unfold oddVal oneBit
  split <;> norm_num
theorem average_pay (n : ℕ) (f : Mask D → ℚ) :
    (fair D).avg (fun u => oddPay n (f u))=oddPay n ((fair D).avg f) := by
  by_cases h : n≤2
  · by_cases ht : n=1
    · simp [oddPay,expectedAt,ht]
      rw [Mass.sub,Mass.const]
    simp [oddPay,expectedAt,h,ht]
  simp only [oddPay,ite_eq_right h,Mass.const]

theorem payable {n : ℕ} {x : ℚ} (hx : 0≤x) (hy : x≤1) :
    0 ≤ expectedAt n x ∧ expectedAt n x ≤ 1 := by
  unfold expectedAt
  split <;> constructor <;> linarith only [hx,hy]

omit [DecidableEq D] in
theorem count_value (hc : ActualClock g P F h Y T) (i : Mask D) (x : ℚ) :
    total (timesOf g T i) (fun b => expectedAt (weight g F b) x) =
    x*g.publicTime P h i+(1-2*x)*Season.Scene.Brief.singleTime g F T i := by
  rw [←total.amount hc,Season.Scene.Brief.singleTime,←total.scale,←total.add]
  exact total.eq fun b _ => by unfold expectedAt;split <;> ring

omit [Fintype D] [DecidableEq D] in
theorem whole_price (H : Finset E) (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h) :
    total (book g T) (fun b => (weight g H b:ℚ)) ≤ g.bill H := by
  rw [total.over]
  exact residual_price hc hh H

omit [Fintype D] [DecidableEq D] in
theorem tracked (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h) {I K : Finset E}
    (hK : K ⊆ I) :
    total (book g T) (fun b => (weight g (I \ K) b:ℚ)) + g.bill K ≤ g.bill I :=
  (add_le_add (whole_price _ hc hh) le_rfl).trans_eq (sum_sdiff hK)

omit [Fintype V] [Fintype D] [DecidableEq D] in
theorem paid_width (g : Net V E D) {K X : Finset E} (hK : K ⊆ X)
    (b : Occ V E) :
    (weight g (X \ K) b:ℚ)+(weight g K b:ℚ)=weight g X b := by
  have he : crossings g (X \ K) b = crossings g X b \ crossings g K b := by
    ext e
    simp only [crossings,Net.crossingSet,mem_filter,mem_sdiff]
    tauto
  have hu := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => g.jump (Net.tag b.2) e≠0) hK)
  simp only [weight,Net.width]
  exact_mod_cast (show (crossings g (X \ K) b).card+(crossings g K b).card=(crossings g X b).card by
    rw [he];exact hu)

end
end R67.Era
