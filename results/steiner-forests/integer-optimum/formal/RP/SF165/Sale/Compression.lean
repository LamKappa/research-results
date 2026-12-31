import RP.SF165.Sale.Constants
import RP.SF165.Core.Recursion
import RP.SF167.Compression
/- Adapted from RP/SF167/Compression.lean for the C21 physical cap. SHA-256 d74e2ef40b23d45d99e0f7911e417648caf7c8e964d9a8acfee3f0cebd5a4e3d. -/

namespace R65.Sale
open Finset R67
noncomputable section
open scoped Classical

def B₀ := (R65.bins M : ℚ)
def eta := 1/B₀
def unit := R65.unitCost M
def slots : ℕ := R65.bins M ^ 3
abbrev Slot := R65.Slot M

theorem B_eq : B₀ = 10^8*refundCap := by
  unfold B₀ R65.bins refundCap
  push_cast
  rfl
theorem B_low : 1 ≤ B₀ := by rw [B_eq];linarith only [ref_min]
theorem B_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one B_low
theorem eta_pos : 0 < eta := div_pos one_pos B_pos
theorem unit_pos : 0 < unit := div_pos one_pos (pow_pos B_pos _)
theorem size_eq : unit*(slots:ℚ) = B₀ := by
  unfold slots
  rw [Nat.cast_pow]
  change 1/B₀^2*B₀^3=B₀
  have h := B_pos
  field_simp
theorem fine : unit = eta^2 := by
  change 1/B₀^2=(1/B₀)^2
  rw [div_pow,one_pow]

namespace Pack
variable {I E D : Type} [DecidableEq I] [Fintype I] [Fintype D]

abbrev Table (I : Type) := Slot × I → ℚ
def init (x : I → ℚ) : Table I := fun o => x o.2/B₀
def slotsOf (a : I → Bid E D) (σ : Mask D) :=
  (univ : Finset (Slot × I)).filter (fun o => σ ∈ (a o.2).claim)
def depthAt (a : I → Bid E D) (σ : Mask D) (z : Table I) :=
  unit * ∑ o ∈ slotsOf a σ, z o
def risk (a : I → Bid E D) (x : I → ℚ) (σ : Mask D) (z : Table I) :=
  volatility (slotsOf a σ) (Bid.fraction a x σ) unit z
def goods (c : I → ℚ) (z : Table I) := ∑ t : Slot, ∑ i, c i * z (t,i)
def interference (h : I → I → ℚ) (z : Table I) :=
  ∑ t : Slot, ∑ i, ∑ j, h i j * z (t,i) * z (t,j)
def estimator (a : I → Bid E D) (x c : I → ℚ) (y : Mask D → ℚ) (z : Table I) :=
  p*unit * goods c z + J*unit * interference (Bid.collision a y) z +
    J/(2*eta) * (∑ σ, y σ * risk a x σ z)

def chosen (z : Table I) (t : Slot) := (univ : Finset I).filter fun i => z (t,i)=1

theorem many (x : ℚ) : unit * (∑ _t : Slot, x) = B₀*x := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  exact congrArg (· * x) size_eq

theorem many' (x : ℚ) : unit * (∑ _t : Slot, x/B₀) = x := by
  rw [many,mul_div_cancel₀ _ B_pos.ne']

omit [DecidableEq I] [Fintype I] in
theorem init_cube {x : I → ℚ} (hm : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : inCube (init x) := by
  intro o
  obtain ⟨hn,hu⟩ := hm o.2
  exact ⟨div_nonneg hn B_pos.le,(div_le_one B_pos).mpr (hu.trans B_low)⟩

omit [DecidableEq I] in
theorem depth_init (a : I → Bid E D) (x : I → ℚ) (σ : Mask D) :
    depthAt a σ (init x) = Bid.fraction a x σ := by
  unfold depthAt slotsOf init
  rw [sum_filter,Fintype.sum_prod_type]
  simp only
  rw [many,mul_sum]
  apply sum_congr rfl
  intro i _
  split
  · exact mul_div_cancel₀ _ B_pos.ne'
  · rw [mul_zero]

omit [DecidableEq I] in
theorem risk_initial (a : I → Bid E D) {x : I → ℚ} (σ : Mask D)
    (_hm : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hv : Bid.fraction a x σ ≤ massCap) :
    risk a x σ (init x) ≤ unit * massCap := by
  have hsum : (∑ o ∈ slotsOf a σ, init x o*(1-init x o)) ≤
      ∑ o ∈ slotsOf a σ, init x o := by
    apply sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (init x i)]
  unfold risk volatility
  rw [show unit * ∑ o ∈ slotsOf a σ, init x o = _ from depth_init a x σ,
    sub_self,zero_pow (by decide),zero_add,pow_two,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum unit_pos.le) unit_pos.le)
  rw [show unit * ∑ o ∈ slotsOf a σ, init x o = _ from depth_init a x σ]
  exact mul_le_mul_of_nonneg_left hv unit_pos.le

theorem public_multi (a : I → Bid E D) (x c : I → ℚ) (y : Mask D → ℚ) :
    multi (estimator a x c y) := by
  unfold estimator
  apply multi.add
  · apply multi.add
    · apply multi.const_mul
      unfold goods
      apply multi.sum
      intro t _
      apply multi.sum
      intro i _
      exact (linear_multi _).const_mul _
    · apply multi.const_mul
      unfold interference
      apply multi.sum
      intro t _
      apply multi.sum
      intro i _
      apply multi.sum
      intro j _
      apply product_multi
      intro he
      have h0 : i=j := congrArg Prod.snd he
      simp [Bid.collision,h0]
  · apply multi.const_mul
    apply multi.sum
    intro j _
    exact (volatility_multi _ _ _).const_mul _

def table [QCode I] (a : I → Bid E D) (x c : I → ℚ) (y : Mask D → ℚ) : Table I :=
  roundPublic (estimator a x c y) (init x)


omit [DecidableEq I] in
theorem goods_init (x c : I → ℚ) : unit * goods c (init x) = ∑ i, x i*c i := by
  unfold goods init
  simp only
  rw [many,mul_sum]
  apply sum_congr rfl
  intro i _
  have h₀ := B_pos
  field_simp

omit [DecidableEq I] in
theorem interference_init (x : I → ℚ) (h : I → I → ℚ) :
    unit * interference h (init x) = ((∑ i, ∑ j, x i*x j*h i j) / B₀) := by
  unfold interference init
  simp only
  rw [many,div_eq_mul_inv,mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  have h₀ := B_pos
  field_simp

theorem start_bound (a : I → Bid E D) (x c : I → ℚ) (y : Mask D → ℚ)
    (hm : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hv : ∀ σ, Bid.fraction a x σ ≤ massCap)
    (hy : ∀ σ, 0 ≤ y σ)
    (hC : (∑ i, ∑ j, x i*x j*Bid.collision a y i j) ≤ refundCap * massCap * ∑ i, x i*c i) :
    estimator a x c y (init x) ≤
      p*(∑ i, x i*c i)+J/B₀*(refundCap*massCap*(∑ i, x i*c i))+(J*eta*massCap/2)*(∑ σ, y σ) := by
  have h1 : (∑ σ, y σ * risk a x σ (init x)) ≤ (∑ σ, y σ) * (unit*massCap) := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (risk_initial a i hm (hv i)) (hy i)
  have ht : J/(2*eta)*((∑ σ, y σ) * (unit*massCap)) = J*eta*massCap/2*(∑ σ, y σ) := by
    rw [fine]
    have he := eta_pos
    field_simp
  have hc := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hC
    B_pos.le) J_pos.le
  have hr := (mul_le_mul_of_nonneg_left h1 (div_nonneg J_pos.le (mul_nonneg (by norm_num) eta_pos.le))).trans_eq ht
  unfold estimator
  rw [mul_assoc,mul_assoc J unit,goods_init,interference_init]
  apply add_le_add _ hr
  apply add_le_add le_rfl
  exact hc.trans_eq (by ring)

omit [DecidableEq I] in
theorem point_bill {z : Table I} (hz : corner z) (c : I → ℚ) (t : Slot) :
    (∑ i, c i * z (t,i)) = ∑ i ∈ chosen z t, c i := by
  rw [chosen,sum_filter]
  apply sum_congr rfl
  intro i _
  rcases hz (t,i) with he|he <;> simp [he]

omit [DecidableEq I] in
theorem point_conflict {z : Table I} (hz : corner z) (h : I → I → ℚ) (t : Slot) :
    (∑ i, ∑ j, h i j * z (t,i) * z (t,j)) =
      ∑ i ∈ chosen z t, ∑ j ∈ chosen z t, h i j := by
  rw [chosen,sum_filter]
  apply sum_congr rfl
  intro i _
  rcases hz (t,i) with he|he
  · simp [he]
  · simp only [he,mul_one]
    exact point_bill hz (h i) t

omit [DecidableEq I] in
theorem depth_pay {z : Table I} (hz : corner z) (a : I → Bid E D) (w : Mask D → ℚ) :
    (∑ σ, w σ * depthAt a σ z) =
      unit * ∑ t : Slot, ∑ i ∈ chosen z t, Bid.debitTo a w i := by
  have he (σ : Mask D) : depthAt a σ z =
      unit * ∑ t : Slot, ∑ i, if σ ∈ (a i).claim then z (t,i) else 0 := by
    rw [depthAt,slotsOf,sum_filter,Fintype.sum_prod_type]
  let q (σ : Mask D) (t : Slot) :=
    w σ * Bid.fraction a (fun i => z (t,i)) σ
  have splitσ (σ : Mask D) : w σ * depthAt a σ z = unit * ∑ t : Slot, q σ t := by
    rw [he,mul_left_comm]
    unfold q Bid.fraction
    rw [mul_sum]
  have byslot (t : Slot) : (∑ σ, q σ t) = ∑ i ∈ chosen z t, Bid.debitTo a w i := by
    unfold q
    rw [← Bid.ledger_sum,← point_bill hz (Bid.debitTo a w) t]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [sum_congr rfl (fun σ _ => splitσ σ),← mul_sum,sum_comm]
  exact congrArg (fun b => unit*b) (sum_congr rfl fun t _ => byslot t)

omit [DecidableEq I] in
theorem risk_end {z : Table I} (hz : corner z) (a : I → Bid E D) (x : I → ℚ) (σ : Mask D) :
    risk a x σ z = (Bid.fraction a x σ - depthAt a σ z)^2 := by
  have h0 : (∑ o ∈ slotsOf a σ, z o * (1-z o)) = 0 := by
    apply sum_eq_zero
    intro i _
    rcases hz i with h|h <;> simp [h]
  unfold risk depthAt volatility
  rw [h0,mul_zero,add_zero]

theorem refund_error {v v' w y : ℚ} (hw : 0 ≤ w ∧ w ≤ y) :
    w*v - w*v' ≤ eta/2*y + 1/(2*eta)*(y*(v-v')^2) := by
  rcases le_total v v' with h | h
  · have hy := hw.1.trans hw.2
    exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left h hw.1)).trans (by have := eta_pos; positivity)
  · have h1 := mul_le_mul_of_nonneg_right hw.2 (sub_nonneg.mpr h)
    have h2 := mul_nonneg (hw.1.trans hw.2) (sq_nonneg (v-v'-eta))
    apply le_trans (show w*v-w*v' ≤ y*(v-v') by linarith only [h1])
    apply le_of_mul_le_mul_left _ (show 0 < 2*eta from mul_pos (by norm_num) eta_pos)
    rw [mul_add,← mul_assoc (2*eta) (1/(2*eta)),mul_div_cancel₀ _ (by have := eta_pos;positivity)]
    linarith only [h2]

end Pack
end
end R65.Sale
