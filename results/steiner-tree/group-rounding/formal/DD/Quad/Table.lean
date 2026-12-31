import DD.Layers
/-! The two rows in §3.2, checked with real exponential moments. -/
namespace DD.Four
open DD.Price
noncomputable section
structure Row where
  j : ℝ
  c : ℝ
  b : ℝ
  k : ℝ
  a : ℝ
  f : ℝ
  w : ℝ
  v : ℝ
  x : ℝ

def strong : Row := ⟨0,2165/10000,142/10000,15358/100000,257/1000,33/1000,
  2166/10000,100/1000,63/1000⟩
def weak : Row := ⟨1,1075/10000,553/100000,8186/100000,123/1000,15/1000,
  1076/10000,36/1000,23/1000⟩

namespace Row
variable (r : Row)

def F' (a : ℝ) := F (a+r.j)
def need (M : ℝ) := 4/3*Δ M+r.v*θ M
def kernel (S : ℝ) := r.c*S+r.b*S^2
def middle (d p : ℝ) :=
  r.kernel (2-d+4*p) - r.k*(4-2*d) - r.a*(4*p) +
  (r.F' 2-r.F' 4) + r.c*p - r.w*d + r.f*d^2

structure Good : Prop where
  j0 : 0 ≤ r.j
  c0 : 0 ≤ r.c
  b0 : 0 ≤ r.b
  k0 : 0 ≤ r.k
  a0 : r.k ≤ r.a
  f0 : 0 ≤ r.f
  v0 : 0 ≤ r.v
  vx : r.v ≤ 2*r.x
  x0 : 0 ≤ r.x
  gc : r.c ≤ G (2+r.j)
  gw : G (2+r.j) ≤ r.w
  jb : 12*r.b ≤ J (2+r.j)
  jf : 2*r.f ≤ J (3+r.j)
  chord : r.F' 2 - r.F' 3 ≤ r.k
  small : r.F' (8/5) - r.F' 2 ≤ (2/5)*r.a
  sat : r.a ≤ r.c + 3*r.b
  paired : r.x ≤ G (2+r.j) - 2*G (3+r.j) + G (4+r.j)
  front : ∀ u, r.v*(1-3/2*u) ≤ r.middle u 0
  back : ∀ u, 0 ≤ u → r.v + 4/3*(8/100*u) ≤ r.middle 0 u

theorem pair_pay (h : r.Good) {σ : ℝ} (l : 0 ≤ σ) (u : σ ≤ 1) :
    r.c * σ + 6*r.b * σ^2 ≤ r.F' (2-σ) - r.F' 2 := by
  have w := F_left (by linarith [h.j0] : 0 < 2-σ+r.j)
    (by linarith : 2-σ+r.j ≤ 2+r.j)
  rw [show (2+r.j)-(2-σ+r.j)=σ by ring] at w
  unfold F'
  linarith only [w,mul_le_mul_of_nonneg_left h.gc l,
    mul_le_mul_of_nonneg_left h.jb (sq_nonneg σ)]

theorem lost (h : r.Good) {u : ℝ} (l : 8/5 ≤ u) (b : u ≤ 3) :
    r.F' u - r.F' 3 ≤ r.k*(3-u) + (r.a-r.k)*max 0 (2-u) := by
  rcases le_total 2 u with e|e
  · rw [max_eq_left (sub_nonpos.mpr e)]
    have z := F_chord (by linarith [h.j0] : 0 < 2+r.j)
      (by linarith : 2+r.j ≤ u+r.j) (by linarith : u+r.j ≤ 3+r.j)
    have w := mul_le_mul_of_nonneg_right h.chord (sub_nonneg.mpr b)
    unfold F' at w ⊢
    linarith only [z,w]
  · rw [max_eq_right (sub_nonneg.mpr e)]
    have z := F_chord (by linarith [h.j0] : 0 < 8/5+r.j)
      (by linarith : 8/5+r.j ≤ u+r.j) (by linarith : u+r.j ≤ 2+r.j)
    have w := mul_le_mul_of_nonneg_right h.small (sub_nonneg.mpr e)
    have u := h.chord
    unfold F' at w u ⊢
    linarith only [z,w,u]
end Row

set_option maxHeartbeats 1500000 in
theorem goodStrong : strong.Good := by
  constructor
  all_goals norm_num [strong,Row.middle,Row.kernel,Row.F']
  · linarith only [G2.1]
  · linarith only [G2.2]
  · linarith only [J2]
  · linarith only [J3]
  · linarith only [F2to3]
  · linarith only [Fsmall0]
  · exact pair_floor0.le
  · intro u
    norm_num [F,d2x1,d4x1,s]
    linarith only [sq_nonneg (u-1637/4720)]
  · intro u h
    norm_num [F,d2x1,d4x1,s]
    linarith only [sq_nonneg u,h]

set_option maxHeartbeats 1500000 in
theorem goodWeak : weak.Good := by
  constructor
  all_goals norm_num [weak,Row.middle,Row.kernel,Row.F']
  · linarith only [G3.1]
  · linarith only [G3.2]
  · linarith only [J3]
  · linarith only [J4]
  · linarith only [F3to4]
  · linarith only [Fsmall1]
  · exact pair_floor1.le
  · intro u
    norm_num [F,d3x1,d5x1,s]
    linarith only [sq_nonneg (u-975/2053)]
  · intro u h
    norm_num [F,d3x1,d5x1,s]
    linarith only [sq_nonneg u,h]
end
end DD.Four
