import BOne.FilmWindows

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Continuum passage with separate rounding. Grade offsets and
support widths are rounded down, both source lengths up. -/
open Filter Topology

def down {I : Type} (z : I → ℝ) (N : ℝ) := fun i => ⌊N*z i⌋₊
def up {I : Type} (z : I → ℝ) (N : ℝ) := fun i => ⌈N*z i⌉₊

theorem below {x y z N : ℝ} (hp : 0 ≤ N) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ z) :
    ⌊N*x⌋₊ + ⌊N*y⌋₊ ≤ ⌊N*z⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_add]
  exact (add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))).trans
    (by rw [←mul_add];exact mul_le_mul_of_nonneg_left h hp)

theorem inside {x y z p q N : ℝ} (hp : 0 ≤ N) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x+2*(y+z) ≤ p+q) :
    ⌊N*x⌋₊ + 2*(⌊N*y⌋₊+⌊N*z⌋₊) ≤ ⌈N*p⌉₊ + ⌈N*q⌉₊ := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  linarith only [Nat.floor_le (mul_nonneg hp hx),Nat.floor_le (mul_nonneg hp hy),
    Nat.floor_le (mul_nonneg hp hz),mul_le_mul_of_nonneg_left h hp,Nat.le_ceil (N*p),Nat.le_ceil (N*q)]

variable {I J K : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J]
  [LinearOrder J] [Field K] [Infinite K]
  (f : Tensor K (Option I) →+* NNReal) (hf : Monotone f)
include hf

theorem ceil_limit {z : I → ℝ} (hz : ∀ i, 0 < z i) :
    Tendsto (fun N : ℝ => (f (polynomial K (up z N)):ℝ) / N) atTop (𝓝 (profile f z)) := by
  apply (scaling_polynomial f hf).limit hz tendsto_id
  intro i
  simpa only [id_eq,up,mul_comm (z i)] using tendsto_nat_ceil_mul_div_atTop (hz i).le

theorem down_limit {z : I → ℝ} (hz : ∀ i, 0 < z i) :
    Tendsto (fun N : ℝ => (f (polynomial K (down z N)):ℝ) / N) atTop (𝓝 (profile f z)) :=
  (scaling_polynomial f hf).floor_limit hz

theorem continuum (B D M : J → I → ℝ) (L R : I → ℝ)
    (hb : ∀ j i, 0 ≤ B j i) (hd : ∀ j i, 0 < D j i) (hm : ∀ j i, 0 < M j i)
    (hl : ∀ i, 0 < L i) (hr : ∀ i, 0 < R i)
    (h : ∀ i j k, j < k → B j i + M j i ≤ B k i)
    (hL : ∀ j i, B j i + M j i ≤ L i)
    (hR : ∀ j i, B j i + M j i ≤ R i)
    (hD : ∀ j i, D j i + 2*(B j i+M j i) ≤ L i + R i) :
    ∑ j, profile f (D j) * profile f (M j) ≤ profile f L * profile f R := by
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ (fun j _ => (down_limit f hf (hd j)).mul (down_limit f hf (hm j))))
    ((ceil_limit f hf hl).mul (ceil_limit f hf hr))
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hs := finite (fun j => down (B j) N) (fun j => down (D j) N)
    (fun j => down (M j) N) f hf (L:=up L N) (R:=up R N)
    (fun i j k hj => below hN.le (hb j i) (hm j i).le (h i j k hj))
    (fun j i => (below hN.le (hb j i) (hm j i).le (hL j i)).trans (Nat.floor_le_ceil _))
    (fun j i => (below hN.le (hb j i) (hm j i).le (hR j i)).trans (Nat.floor_le_ceil _))
    (fun j i => inside hN.le (hd j i).le (hb j i) (hm j i).le (hD j i))
  simp only [div_mul_div_comm,←sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hs

end BOne.Filtration
