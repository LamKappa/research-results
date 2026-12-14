import Param.Policy
import OBP.State

/-! Grid, sizes and prices for the small-item adversary. Parameters are
constructed from the actual size promise and desired gap in Choose. -/
noncomputable section
namespace OBP.Param

def den (r : ℕ) : ℝ := (r:ℝ)^2+r+1
def alpha (r : ℕ) : ℝ := (r:ℝ)*(r+1) / den r

theorem den_pos (r : ℕ) : 0 < den r := by unfold den; positivity

theorem ratio_gt {r : ℕ} (hr : 3 ≤ r) : 2 < ratio r := by
  unfold ratio
  exact lt_add_of_pos_right _ (div_pos (by exact_mod_cast (show 0 < r by omega)) (den_pos r))

theorem ratio_lt (r : ℕ) : ratio r < 5/2 := by
  have h : (r:ℝ) / den r < 1/2 := by
    rw [div_lt_iff₀ (den_pos r)]
    unfold den
    nlinarith [sq_nonneg ((r:ℝ)-1/2)]
  change 2 + (r:ℝ) / den r < 5/2
  linarith

theorem alpha_id (r : ℕ) : alpha r = 1 - 1 / den r := by
  have h := den_pos r
  unfold alpha
  field_simp
  unfold den
  ring

structure Scale (r : ℕ) (η : ℝ) where
  band : Band r η
  N : ℕ
  u : ℝ
  τ : ℝ
  ρ : ℝ
  unit : ((r:ℝ)+1)*τ = 1
  grid : τ = N*u
  pos : 0 < u
  tiny : (3*(r:ℝ)+1)*u < τ
  cap : τ+3*u ≤ η
  high : 2 < ρ
  low : ρ < ratio r
  slack : 6*(r:ℝ)^2*(ratio r-1)*u < ratio r-ρ

namespace Scale
variable {r : ℕ} {η : ℝ} (d : Scale r η)
def b := d.τ - 2*d.u
def y := d.τ + 3*d.u
def X := d.b + ((r:ℝ)-1)*d.y
def γ := (d.ρ-1)/(1-d.u)
def plan : Plan :=
  ⟨d.u, η, fun s => s = d.y, d.ρ, d.γ, d.τ/r, d.γ-alpha r, (ratio r-d.ρ)/2⟩

theorem r3 : ∀ _ : Scale r η, (3:ℝ) ≤ r := fun g => by exact_mod_cast g.band.1
theorem rpos : ∀ _ : Scale r η, (0:ℝ) < r := fun g => by linarith [g.r3]

theorem margin : 10*d.u < d.τ := by
  have h := mul_le_mul_of_nonneg_right d.r3 d.pos.le
  linarith only [h,d.tiny]

theorem tp : 0 < d.τ := by linarith [d.margin,d.pos]
theorem bp : 0 < d.b := by unfold b; linarith [d.margin,d.pos]
theorem yp : 0 < d.y := by unfold y; linarith [d.tp,d.pos]
theorem ycap : d.y ≤ η := d.cap
theorem yunit : d.y ≤ 1 := d.ycap.trans (d.band.small.trans (by norm_num))
theorem bu : d.b ≤ d.y := by unfold b y; linarith [d.pos]
theorem uu : d.u ≤ d.y := by unfold y; linarith [d.tp,d.pos]
theorem up : 0 < 1-d.u := by linarith [d.uu,d.ycap,d.band.small]

theorem volume : d.X = 1-d.τ+(3*(r:ℝ)-5)*d.u := by
  unfold X b y
  linarith only [d.unit]

theorem xp : 0 < d.X :=
  add_pos_of_pos_of_nonneg d.bp (mul_nonneg (by linarith [d.r3]) d.yp.le)

theorem xu : d.X < 1 := by rw [d.volume]; linarith [d.tiny,d.pos]
theorem xb : 1 < d.X+d.b := by
  rw [d.volume,b]
  linarith [mul_le_mul_of_nonneg_right d.r3 d.pos.le,d.pos]

theorem xy : 1 < d.X+d.y := by linarith [d.xb,d.bu]
theorem batch : (r:ℝ)*d.y ≤ 1-d.u := by
  unfold y
  linarith only [d.tiny,d.unit]

theorem one_grid : (↑((r+1)*d.N):ℝ)*d.u = 1 := by
  rw [Nat.cast_mul, Nat.cast_succ, mul_assoc,← d.grid,d.unit]

theorem y_grid : ∃ k : ℕ, d.y = k*d.u :=
  ⟨d.N+3, by unfold y; rw [d.grid]; push_cast; ring⟩

theorem b_grid : ∃ k : ℕ, d.b = k*d.u :=
  grid_sub d.pos ⟨d.N,d.grid⟩ ⟨2,by norm_num⟩ (by linarith [d.margin,d.pos])

theorem X_grid : ∃ n : ℕ, ((n:ℝ)+1)*d.u = d.X := by
  obtain ⟨j,hj⟩ := d.y_grid
  have he : ((r:ℝ)-1)*d.y = (↑((r-1)*j):ℝ)*d.u := by
    rw [hj,Nat.cast_mul,Nat.cast_sub (show 1 ≤ r by have := d.band.1; omega),Nat.cast_one,mul_assoc]
  obtain ⟨k,hk⟩ := grid_add d.b_grid ⟨_,he⟩
  cases k with
  | zero =>
    change d.X = (0:ℕ)*d.u at hk
    simp only [Nat.cast_zero,zero_mul] at hk
    exact d.xp.ne' hk |>.elim
  | succ k =>
    rw [Nat.cast_succ] at hk
    exact ⟨k,hk.symm⟩

end Scale
end OBP.Param
