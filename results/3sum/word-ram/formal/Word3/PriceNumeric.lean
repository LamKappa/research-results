import Word3.Variance
import Word3.Cones

/-! From the homogeneous sign test to the price of the weighted star.
Distances, not squared distances, enter the final price. -/
noncomputable section
namespace Word3.Price

def inv (a b c : ℝ) := 17728^2/a+37727^2/b+30617^2/c

theorem inv_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < inv a b c := by unfold inv; positivity

theorem weighted_cs {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (r s t : ℝ) :
    (17728*r + 37727*s + 30617*t)^2 ≤ (a*r^2+b*s^2+c*t^2)*inv a b c := by
  rw [← sub_nonneg]
  have h : (a*r^2+b*s^2+c*t^2)*inv a b c - (17728*r + 37727*s + 30617*t)^2 =
      (a*r*37727 - b*s*17728)^2/(a*b) + (a*r*30617 - c*t*17728)^2/(a*c) +
      (b*s*30617 - c*t*37727)^2/(b*c) := by
    unfold inv
    field_simp
    ring
  rw [h]
  positivity

theorem T_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < T x y z := by
  unfold T excess S
  ring_nf
  positivity

theorem D_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < D x y z := by
  unfold D
  have h0 := T_pos hx hy hz
  have h1 := T_pos hy hz hx
  have h2 := T_pos hz hx hy
  positivity

theorem den_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < den x y z := by unfold den; positivity

def c0 (x y z : ℝ) := 671*den x y z/D x y z
def c1 (x y z : ℝ) := 1178*den x y z/D x y z
def c2 (x y z : ℝ) := 1000*den x y z/D x y z

def triV (x y z : ℝ) :=
  V (S x y z/den x y z) (S y z x/den x y z) (S z x y/den x y z)
    (T x y z/den x y z) (T y z x/den x y z) (T z x y/den x y z)
    (c0 x y z) (c1 x y z) (c2 x y z) (excess x y z/den x y z)

def triI (x y z : ℝ) :=
  inv (c0 x y z * (T x y z/den x y z)) (c1 x y z * (T y z x/den x y z))
    (c2 x y z * (T z x y/den x y z))

theorem triV_eq {x y z : ℝ} (hD : 0 < D x y z) (hd : 0 < den x y z) :
    triV x y z = B x y z / (4*(D x y z)^2*(den x y z)^2) := by
  unfold triV V c0 c1 c2 psi B H K
  field_simp

theorem triI_eq {x y z : ℝ} (hD : 0 < D x y z) (hd : 0 < den x y z)
    (ht0 : 0 < T x y z) (ht1 : 0 < T y z x) (ht2 : 0 < T z x y) :
    triI x y z = D x y z * A x y z / (671*1178*1000*H x y z) := by
  unfold triI inv c0 c1 c2 A H
  field_simp

theorem test {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    triV x y z * triI x y z ≤ (J x y z / den x y z)^2 := by
  have hD := D_pos hx hy hz
  have hd := den_pos hx hy hz
  have ht0 := T_pos hx hy hz
  have ht1 := T_pos hy hz hx
  have ht2 := T_pos hz hx hy
  have hH : 0 < H x y z := mul_pos (mul_pos ht0 ht1) ht2
  have h := polynomial_nonneg hx.le hy.le hz.le
  unfold P at h
  rw [triV_eq hD hd, triI_eq hD hd ht0 ht1 ht2]
  field_simp
  linarith only [h]

end Word3.Price
