import DD.Tile.Roles
import DD.Early
/-! Algebra of a nominal fork. Here z is the stem, u and v the two
remaining lengths. The aperture is carried by the same fork. -/
namespace DD.Tile

structure Geo where
  x : ℝ
  y : ℝ
  z : ℝ
  u : ℝ
  v : ℝ
  q : ℝ

namespace Geo
noncomputable section
def g (a : Geo) := a.y-a.x
def t (a : Geo) := a.x+a.z
def r (a : Geo) := a.x-a.z
def w (a : Geo) := (a.x-a.u)/2
def W (a : Geo) := (a.y-a.v)/2
def G (a : Geo) := a.x-a.w
def H (a : Geo) := a.y-a.W
def k (a : Geo) := Early.cap a.x a.u a.v a.G a.H
def d (a : Geo) := min a.k a.z
def o (a : Geo) := min a.u a.d+min a.v a.d-a.d
def excess (a : Geo) := max 0 (a.v-a.x)
def uStar (a : Geo) := max 0 (a.k-a.z)
def vStar (a : Geo) := max 0 (min a.k (max a.u a.v)-a.z)
def pressure (a : Geo) := Price.E₂*a.vStar + Price.E₃*(a.uStar-a.vStar)
def energy (a : Geo) := a.uStar - max 0 (min a.k a.u-a.z) - max 0 (min a.k a.v-a.z)
def bare (a : Geo) :=
  (23/18-Price.B)*a.z + Price.L*a.g + Price.tau*max 0 (a.z-a.k) +
  Price.L*(max 0 (a.u-a.k) + max 0 (a.v-a.k)) - Price.E*a.energy

structure Legal (a : Geo) : Prop where
  z0 : 0 ≤ a.z
  zx : a.z ≤ a.x
  xy : a.x ≤ a.y
  u0 : 0 ≤ a.u
  ux : a.u ≤ a.x
  v0 : 0 ≤ a.v
  vy : a.v ≤ a.y
namespace Legal
variable {a : Geo} (h : a.Legal)
include h

theorem x0 : 0 ≤ a.x := h.z0.trans h.zx
theorem y0 : 0 ≤ a.y := h.x0.trans h.xy
theorem g0 : 0 ≤ a.g := sub_nonneg.mpr h.xy
theorem r0 : 0 ≤ a.r := sub_nonneg.mpr h.zx
theorem rt : a.r ≤ a.t := by unfold r t;linarith [h.z0]
theorem w0 : 0 ≤ a.w := by unfold w;linarith [h.ux]
theorem W0 : 0 ≤ a.W := by unfold W;linarith [h.vy]
theorem G0 : 0 ≤ a.G := by unfold G w;linarith [h.x0,h.u0]
theorem H0 : 0 ≤ a.H := by unfold H W;linarith [h.y0,h.v0]

theorem uk : a.u ≤ a.k := by
  unfold k Early.cap
  exact le_min h.ux (le_min (le_add_of_nonneg_right h.v0)
    ((le_max_left ..).trans (le_max_left ..)))

theorem vk : min a.x a.v ≤ a.k := by
  unfold k Early.cap
  exact le_min (min_le_left ..) (le_min ((min_le_right ..).trans (le_add_of_nonneg_left h.u0))
    ((min_le_right ..).trans ((le_max_right ..).trans (le_max_left ..))))

theorem k0 : 0 ≤ a.k := h.u0.trans h.uk
theorem d0 : 0 ≤ a.d := le_min h.k0 h.z0
omit h in
theorem kx (a : Geo) : a.k ≤ a.x := min_le_left ..
omit h in
theorem kuv (a : Geo) : a.k ≤ a.u+a.v := (min_le_right ..).trans (min_le_left ..)
omit h in
theorem dk (a : Geo) : a.d ≤ a.k := min_le_left ..
omit h in
theorem dz (a : Geo) : a.d ≤ a.z := min_le_right ..

omit h in
theorem v_cut : a.v-a.excess = min a.x a.v := by
  unfold excess
  rcases le_total a.v a.x with z|z
  · rw [min_eq_right z,max_eq_left (sub_nonpos.mpr z),sub_zero]
  · rw [min_eq_left z,max_eq_right (sub_nonneg.mpr z)];ring

theorem kv : min a.k a.v = min a.x a.v := by
  exact le_antisymm (min_le_min (kx a) le_rfl) (le_min h.vk (min_le_right ..))

theorem k_cut : a.k ≤ a.u + (a.v-a.excess) := by
  rw [v_cut (a:=a)]
  rcases min_choice a.x a.v with e|e
  · rw [e];exact (kx a).trans (le_add_of_nonneg_left h.u0)
  · rw [e];exact kuv a

theorem o0 : 0 ≤ a.o := by
  unfold o
  rw [sub_nonneg]
  rcases min_choice a.u a.d with e|e <;> rcases min_choice a.v a.d with f|f <;>
    rw [e,f] <;> linarith [h.d0,h.u0,h.v0,dk a,kuv a]

omit h in
theorem o_id (a : Geo) : a.o = min (min a.u a.v) (min a.d (a.u+a.v-a.d)) := by
  unfold o; simp only [min_def];split_ifs <;> linarith

theorem single (u : a.u=0) : a.k = min a.x a.v ∧ a.o = 0 := by
  have k := le_antisymm (le_min (kx a) (by simpa only [u,zero_add] using kuv a)) h.vk
  refine ⟨k,?_⟩
  have dv := (dk a).trans (k.trans_le (min_le_right ..))
  rw [o,u,min_eq_left h.d0,min_eq_right dv];ring

omit h in
theorem credit (a : Geo) : a.uStar = a.k-a.d ∧ max 0 (a.z-a.k) = a.z-a.d := by
  unfold uStar d
  rcases le_total a.k a.z with h|h <;>
    simp only [min_def,max_def] <;> split_ifs <;> constructor <;> linarith

theorem maxV : a.vStar = max 0 (max (a.u-a.z) (a.v-a.excess-a.z)) := by
  rw [vStar,v_cut (a:=a),←h.kv]
  have l : min a.k (max a.u a.v) = max a.u (min a.k a.v) := by
    rw [min_max_distrib_left,min_eq_right h.uk]
  rw [l];congr 1;rcases le_total a.u (min a.k a.v) with e|e
  · rw [max_eq_right e,max_eq_right (by linarith : a.u-a.z ≤ min a.k a.v-a.z)]
  · rw [max_eq_left e,max_eq_left (by linarith : min a.k a.v-a.z ≤ a.u-a.z)]

theorem mass : a.energy = a.k - a.u - (a.v-a.excess) + a.o := by
  have aux (b : ℝ) : max 0 (min a.k b-a.z) = min a.k b - min b a.d := by
    have e : min b a.d = min (min a.k b) a.z := by
      rw [d,←min_assoc,min_comm b a.k]
    rw [e]
    rcases le_total (min a.k b) a.z with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_self]
    · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
  rw [energy,(credit a).1,aux,aux,min_eq_right h.uk,h.kv,v_cut (a:=a),o]
  ring

theorem opening : a.bare =
    (23/18-Price.B)*a.z+Price.L*a.g+Price.tau*(a.z-a.d)+Price.L*a.excess -
      Price.E*(a.k-a.u-(a.v-a.excess)+a.o) := by
  have e : max 0 (a.v-a.k) = a.excess := by
    rcases le_total a.x a.v with h'|h'
    · have k := le_antisymm (kx a) (by simpa only [min_eq_left h'] using h.vk)
      rw [k];rfl
    · have vk' : a.v ≤ a.k := by simpa only [min_eq_right h'] using h.vk
      rw [max_eq_left (sub_nonpos.mpr vk'),excess,max_eq_left (sub_nonpos.mpr h')]
  rw [bare,(credit a).2,max_eq_left (sub_nonpos.mpr h.uk),zero_add,e,h.mass]
end Legal
end
end Geo
end DD.Tile
