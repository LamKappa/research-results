import DD.Quad.Table
import DD.Quad.Count
namespace DD.Four
open Price Clock
noncomputable section
namespace Row
variable (r : Row)

def loss (u v w z : ℝ) :=
  r.F' u + r.F' v + r.F' w + r.F' z - 4*r.F' 3

theorem charge {m S u v w z : ℝ} (g : r.Good) (h : Stats m S u v w z)
    (u0 : 8/5 ≤ u) (v0 : 8/5 ≤ v) (w0 : 8/5 ≤ w) (z0 : 8/5 ≤ z)
    (u1 : u ≤ 3) (v1 : v ≤ 3) (w1 : w ≤ 3) (z1 : z ≤ 3) :
    r.loss u v w z ≤ r.k*(4-2*surplus m) + r.a*(4*deficit m + (S-base m)) := by
  have a := r.lost g u0 u1
  have b := r.lost g v0 v1
  have c := r.lost g w0 w1
  have d := r.lost g z0 z1
  have k := mul_le_mul_of_nonneg_left h.rows g.k0
  have l := mul_le_mul_of_nonneg_left h.high (sub_nonneg.mpr g.a0)
  unfold deficit at l
  unfold loss
  unfold deficit at k ⊢
  linarith only [a,b,c,d,k,l]

theorem kernel_drop {m S : ℝ} (g : r.Good) (b : base m ≤ S) (lim : m ≤ 5/2) :
    r.kernel (base m) + r.a*(S-base m) ≤ r.kernel S := by
  have e : 3/2 ≤ base m := by
    have h : surplus m ≤ 1/2 := max_le (by norm_num) (by linarith)
    have j : 0 ≤ deficit m := le_max_left ..
    unfold base;linarith only [h,j]
  have x : 3 ≤ S+base m := by linarith
  have y := mul_le_mul_of_nonneg_left x g.b0
  have t : 0 ≤ (r.c-r.a+r.b*(S+base m)) * (S-base m) :=
    mul_nonneg (by linarith only [y,g.sat]) (sub_nonneg.mpr b)
  unfold kernel
  linarith only [t]

theorem moment_drop {m : ℝ} (g : r.Good) (lo : 1 ≤ m) (lim : m ≤ 5/2) :
    r.F' 2 + r.c * deficit m - r.w * surplus m + r.f*(surplus m)^2 ≤ r.F' m := by
  unfold F' deficit surplus
  have j := g.j0
  rcases le_total m 2 with z|z
  · rw [max_eq_right (sub_nonneg.mpr z),max_eq_left (sub_nonpos.mpr z)]
    have p := F_left (by linarith : 0 < m+r.j) (by linarith : m+r.j ≤ 2+r.j)
    rw [show 2+r.j-(m+r.j)=2-m by ring] at p
    have l : 0 ≤ J (2+r.j) := le_trans (mul_nonneg (by norm_num) g.b0) g.jb
    linarith only [p,mul_le_mul_of_nonneg_left g.gc (sub_nonneg.mpr z),
      mul_nonneg (sq_nonneg (2-m)) l]
  · rw [max_eq_left (sub_nonpos.mpr z),max_eq_right (sub_nonneg.mpr z)]
    have p := F_right (by linarith : 0 < 2+r.j) (by linarith : 2+r.j ≤ m+r.j)
      (by linarith : m+r.j ≤ 3+r.j)
    rw [show m+r.j-(2+r.j)=m-2 by ring] at p
    linarith only [p,mul_le_mul_of_nonneg_left g.gw (sub_nonneg.mpr z),
      mul_le_mul_of_nonneg_left g.jf (sq_nonneg (m-2))]

theorem typical {M m S u v w z : ℝ} (g : r.Good) (h : Stats m S u v w z)
    (u0 : 8/5 ≤ u) (v0 : 8/5 ≤ v) (w0 : 8/5 ≤ w) (z0 : 8/5 ≤ z)
    (u1 : u ≤ 3) (v1 : v ≤ 3) (w1 : w ≤ 3) (z1 : z ≤ 3)
    (hm : m ≤ M) (hm' : 69/50 ≤ M) (lim : m ≤ 5/2) :
    r.need M ≤ r.kernel S - r.loss u v w z + r.F' m - r.F' 4 := by
  have cost := r.charge g h u0 v0 w0 z0 u1 v1 w1 z1
  have pos := r.kernel_drop g h.sum lim
  have tail_ := r.moment_drop g h.low lim
  have h0 : r.middle (surplus m) (deficit m) ≤
      r.kernel S - r.loss u v w z + r.F' m - r.F' 4 := by
    unfold middle
    change r.kernel (base m) - _ - _ + _ + _ - _ + _ ≤ _
    linarith only [cost,pos,tail_]
  apply le_trans _ h0
  unfold need
  rcases le_total m 2 with le|le
  · have t : surplus m = 0 := max_eq_left (sub_nonpos.mpr le)
    rw [t]
    have d := (Δ_bound hm').trans (mul_le_mul_of_nonneg_left
      (max_le_max (le_refl 0) (sub_le_sub_left hm 2)) (by norm_num))
    change Δ M ≤ 8/100*deficit m at d
    have q := mul_le_mul_of_nonneg_left (θ_bounds M).2 g.v0
    linarith only [g.back (deficit m) (le_max_left ..),d,q]
  · have t : deficit m = 0 := max_eq_left (sub_nonpos.mpr le)
    have j := (θ_mono (by linarith : 0 < m) hm).trans (θ_front le lim)
    rw [t,Δ_empty (le.trans hm),surplus,max_eq_right (sub_nonneg.mpr le)]
    linarith only [g.front (m-2),mul_le_mul_of_nonneg_left j g.v0]

theorem far {m M S : ℝ} (g : r.Good) (large : 5/2 ≤ m) (lim : m ≤ M)
    (lo : base m ≤ S) (nn : 0 ≤ S) :
    r.need M ≤ (G (2+r.j)-2*G (3+r.j)+G (4+r.j))*S/3 := by
  rw [need,Δ_empty (by linarith)]
  have hn := mul_nonneg (le_trans g.x0 g.paired) nn
  by_cases hi : 3 ≤ m
  · rw [θ_empty (hi.trans lim)]
    linarith
  have z := le_of_not_ge hi
  have th := (θ_mono (by linarith : 0 < m) lim).trans (θ_back large z)
  have h : 3*(3-m) ≤ S := by
    unfold base surplus deficit at lo
    rw [max_eq_right (by linarith : 0 ≤ m-2),max_eq_left (by linarith : 2-m ≤ 0)] at lo
    linarith
  linarith only [mul_le_mul_of_nonneg_left th g.v0,
    mul_le_mul_of_nonneg_left g.vx (sub_nonneg.mpr z),mul_le_mul_of_nonneg_left h g.x0,
    mul_le_mul_of_nonneg_right g.paired nn]
end Row
end
end DD.Four
