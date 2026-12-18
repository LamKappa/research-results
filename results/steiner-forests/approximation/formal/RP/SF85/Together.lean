import RP.SF85.DayPay
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era.Season
variable [tune : Precision]
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}


abbrev Gifts (V E : Type) := Era V E → Finset V → Finset V → ℚ

def receipts (g : Net V E D) (P F : Finset E) (G : Gifts V E)
    (r : Era V E) (J : Finset V) :=
  ∑ U ∈ traffic g P F r J,G r U J

def resources (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (s : ℚ) (l : Shift) (G : Gifts V E) (r : Era V E) (J : Finset V) :=
  receipts g P F G r J + allowance g P F T s l r J - due g P F r J

def lifetime (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :=
  T.filter fun r => 0 < count g P F r J

def signedGift (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (s : ℚ) (l : Shift) (G : Gifts V E) (J : Finset V) :=
  ∑ r ∈ lifetime g P F T J, resources g P F T s l G r J * r.len

def totalGift (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (G : Gifts V E) :=
  ∑ r ∈ T, ∑ U ∈ g.active r.old,
    (∑ J ∈ owners g P F (word g U),G r U J)*r.len

omit tune in
theorem read_receipts (g : Net V E D) (P F : Finset E)
    (G : Gifts V E) (r : Era V E) :
    (∑ J ∈ working g P F r,receipts g P F G r J) =
    ∑ U ∈ g.active r.old, ∑ J ∈ owners g P F (word g U),G r U J := by
  unfold receipts traffic
  simp only [sum_filter]
  rw [sum_comm (s:=working g P F r)]
  apply sum_congr rfl
  intro U hu
  rw [←sum_filter]
  congr 1
  ext J
  exact mem_filter.trans (and_iff_right_of_imp fun h =>
    working_iff.mpr (card_pos.mpr ⟨U,mem_filter.mpr ⟨hu,h⟩⟩))

theorem totals_per (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (s : ℚ) (l : Shift) (G : Gifts V E) :
    (∑ J,signedGift g P F T s l G J) =
      ∑ r ∈ T,(∑ J ∈ working g P F r,resources g P F T s l G r J)*r.len := by
  unfold signedGift lifetime
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_mul,working,sum_filter]

include hc
omit tune in
theorem funds_total (hr : r ∈ T) :
    (∑ J ∈ working g P F r,due g P F r J) * r.len = k*groupCharge g r := by
  rw [by_actor hc hr,sum_congr rfl (fun _ h => full_charge hc hr h),
    sum_const,group_total,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring

theorem paid_gap (hr : r ∈ T) (s : ℚ) (l : Shift) :
    (∑ J ∈ working g P F r,allowance g P F T s l r J) * r.len ≤
       (1+pad)*(∑ C ∈ clusters g r,gap g P F T s l r C*r.len) := by
  rw [by_actor hc hr,←sum_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ r.pos.le
  rw [mul_sum]
  exact sum_le_sum fun C hC => exception_bound hc hr hC s l

omit hc in
theorem total_pad (ht : tiny ≤ ε) :
    (1+pad)*(3*tiny) ≤ 6*ε := by
  have h₁ : pad*tiny=ε := by
    rw [pad,tiny,mul_assoc,one_div,mul_inv_cancel₀ positive_base.ne',mul_one]
  linarith only [ht,h₁]

theorem whole_history (G : Gifts V E)
    (hf : g.Minimal P F) (hh : g.Progress P g.cost h) (hi : tiny ≤ ε)
    (ht : totalGap g P F T s l ≤ 3*tiny*g.bill F)
    (hp : ∀ J, (-2*ε)*age g P F T J ≤ signedGift g P F T s l G J) :
    k*Y ≤ totalGift g P F T G + 7*ε*g.bill F := by
  have hs := sum_le_sum (s:=univ) fun J _ => hp J
  rw [← mul_sum] at hs
  rw [totals_per] at hs
  have hr (r : Era V E) (hr : r ∈ T) :
      (∑ J ∈ working g P F r, resources g P F T s l G r J)*r.len ≤
       (∑ U ∈ g.active r.old, (∑ J ∈ owners g P F (word g U),G r U J)*r.len) +
       (1+pad)*(∑ C ∈ clusters g r,gap g P F T s l r C*r.len) - k*groupCharge g r := by
    simp only [resources,sum_sub_distrib,sum_add_distrib,sub_mul,add_mul,
      read_receipts,funds_total hc hr]
    rw [←sum_mul]
    linarith only [paid_gap hc hr s l]
  have he := hs.trans (sum_le_sum hr)
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,hc.bill] at he
  unfold totalGift
  unfold totalGap at ht
  have he₀ := mul_le_mul_of_nonneg_left (total_ages hc hf hh) eps_pos.le
  have he₁ := mul_le_mul_of_nonneg_left ht (add_nonneg (by norm_num : (0:ℚ)≤1) pad_nn)
  have he₂ := mul_le_mul_of_nonneg_right (total_pad hi) (g.bill_nn F)
  linarith only [he,he₀,he₁,he₂]
end Era.Season
end
end R85
