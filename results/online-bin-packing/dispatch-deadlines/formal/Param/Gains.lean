import Param.Prices
import Param.Stock

/-! Stock changes for a stopped block and for the final b.
All inequalities hold uniformly in the number of blocks r. -/
noncomputable section
namespace OBP.Param.Scale
variable {r : ℕ} {η : ℝ} (d : Scale r η)

def net (i z : ℝ) := d.X + i*d.b + z - 1

theorem regular_gain {i q f : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r*((r:ℝ)-1))
    (lo : q*(d.τ/r) ≤ f) (hi : f ≤ i*d.τ+3*r*d.u)
    (off : 0 ≤ i-r+((r:ℝ)+1)*(i*((r:ℝ)-1)-q)) :
    (ratio r-d.ρ)/2 ≤ i+2-d.ρ-d.γ*(f+q*d.y) := by
  let e := i*((r:ℝ)-1)-q
  have nn : 0 ≤ f+q*d.y := add_nonneg
    ((mul_nonneg hq (div_nonneg d.tp.le d.rpos.le)).trans lo)
    (mul_nonneg hq d.yp.le)
  have volume : f+q*d.y ≤ (i*r-e)*d.τ+3*(r:ℝ)^2*d.u := by
    unfold e y
    linarith only [hi, mul_le_mul_of_nonneg_right hqr d.pos.le]
  have off' : 0 ≤ i+2-ratio r-(ratio r-1)*((i*r-e)*d.τ) := by
    rw [d.offset]
    exact div_nonneg off (den_pos r).le
  have cp' : 0 ≤ ratio r - 1 := by linarith [d.cp]
  linarith only [off',d.slack,mul_le_mul_of_nonneg_left volume cp',
    mul_le_mul_of_nonneg_right d.gamma_hi nn]

theorem opening_y {i q : ℕ} (hi : i ≤ r) (hq : q < i*(r-1)) :
    d.y+(i*d.b+d.u) ≤ 1 ∧
    q*(d.τ/r) ≤ d.net i d.y ∧ d.net i d.y ≤ i*d.τ + 3*r*d.u ∧
    (ratio r-d.ρ)/2 ≤ i+2-d.ρ-d.γ*(d.net i d.y+q*d.y) := by
  have ir : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hr : 1 ≤ r := by have := d.band.1; omega
  have ie : (q:ℝ)+1 ≤ i*((r:ℝ)-1) := by
    have qq := Nat.cast_le (α:=ℝ) |>.mpr (Nat.succ_le_of_lt hq)
    rwa [Nat.cast_mul,Nat.cast_succ,Nat.cast_sub hr,Nat.cast_one] at qq
  have qi : (q:ℝ) ≤ i*(r:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  have ih := mul_le_mul_of_nonneg_right ir d.bp.le
  have fit : d.y+(i*d.b+d.u) ≤ 1 := by
    unfold b at ih
    unfold y b
    linarith only [ih,d.unit,d.pos,mul_le_mul_of_nonneg_right d.r3 d.pos.le]
  have lo : (q:ℝ)*(d.τ/r) ≤ d.net i d.y := by
    have low := mul_le_mul_of_nonneg_right qi (div_nonneg d.tp.le d.rpos.le)
    rw [mul_assoc,d.fee_id] at low
    unfold net
    rw [d.volume]
    unfold b y
    linarith only [low,mul_le_mul_of_nonneg_right ir d.pos.le,
      mul_le_mul_of_nonneg_right d.r3 d.pos.le,d.pos]
  have hi' : d.net i d.y ≤ i*d.τ + 3*r*d.u := by
    unfold net
    rw [d.volume]
    unfold b y
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) d.pos.le,d.pos]
  refine ⟨fit,lo,hi',d.regular_gain (Nat.cast_nonneg _) ?_ lo hi' ?_⟩
  · linarith [mul_le_mul_of_nonneg_right ir (show 0 ≤ (r:ℝ)-1 by linarith [d.r3])]
  · linarith only [mul_le_mul_of_nonneg_left ie (show 0 ≤ (r:ℝ)+1 by positivity),
      Nat.cast_nonneg (α:=ℝ) i]

theorem final_b :
    d.b+(r*d.b+d.u) ≤ 1 ∧
    (↑(r*(r-1)):ℝ)*(d.τ/r) ≤ d.net r d.b ∧ d.net r d.b ≤ r*d.τ + 3*r*d.u ∧
    (ratio r-d.ρ)/2 ≤ (r:ℝ)+2-d.ρ-d.γ*(d.net r d.b+↑(r*(r-1))*d.y) := by
  have hr : 1 ≤ r := by have := d.band.1; omega
  have eq : (↑(r*(r-1)):ℝ) = r*((r:ℝ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub hr,Nat.cast_one]
  have fit : d.b+(r*d.b+d.u) ≤ 1 := by
    unfold b
    linarith only [d.unit, mul_pos d.rpos d.pos,d.pos]
  have lo : (↑(r*(r-1)):ℝ)*(d.τ/r) ≤ d.net r d.b := by
    rw [eq, mul_comm (r:ℝ),mul_assoc,d.fee_id,net,d.volume,b]
    linarith only [d.margin,d.pos,mul_pos d.rpos d.pos]
  have hi : d.net r d.b ≤ r*d.τ + 3*r*d.u := by
    rw [net,d.volume,b]
    linarith only [d.pos,mul_pos d.rpos d.pos]
  exact ⟨fit,lo,hi,d.regular_gain (Nat.cast_nonneg _) eq.le lo hi (by rw [eq]; ring_nf; exact le_rfl)⟩

end OBP.Param.Scale
