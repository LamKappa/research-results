import BOne.GainScalar

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

variable {h v w t : ℝ}

theorem moving_mix (hh : 0 < h) (hw : 0 ≤ w) (ht : t ∈ Icc (0:ℝ) 1) :
    moving h (t*w) ≤ (1-t)*(1+h)+t*moving h w := by
  have ht0 := ht.1
  have ht1 := sub_nonneg.mpr ht.2
  unfold moving
  field_simp
  nlinarith only [mul_nonneg (show 0 ≤ t*(1-t)*h^2*w^2 by positivity)
    (show 0 ≤ 1+h by positivity),
    show 0 ≤ t*(1-t)*h^2*w^2 by positivity]

theorem reach_mix (hh : 0 < h) (hv : v ∈ Icc (0:ℝ) 1)
    (hw : 0 ≤ w) (ht : t ∈ Icc (0:ℝ) 1) :
    reach h v (t*w) ≤ (1-t)*(1+h)+t*reach h v w := by
  have hb := (reach_bounds hh hv hw).2.1
  have hle : seat h v ≤ reach h v w := le_max_left _ _
  apply max_le
  · nlinarith only [hle,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2)]
  exact (moving_mix hh hw ht).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1))

structure Leg (f : ℝ → ℝ) : Prop where
  mono : MonotoneOn f (Ici 0)
  convex : ConvexOn ℝ (Ici 0) f
  move : ∀ r s : ℝ, 0 ≤ r → r ≤ s → f s - f r ≤ s-r

variable {f : ℝ → ℝ} (L : Leg f)
include L

def difference (f : ℝ → ℝ) (h v w : ℝ) := f (1+h) - f (reach h v w)

theorem Leg.nonneg (hh : 0 < h) (hv : v ∈ Icc (0:ℝ) 1) (hw : 0 ≤ w) :
    0 ≤ difference f h v w := by
  have hb := reach_bounds hh hv hw
  exact sub_nonneg.mpr (L.mono (zero_le_one.trans hb.1) (by positivity : 0 ≤ 1+h) hb.2.1)

theorem Leg.scale (hh : 0 < h) (hv : v ∈ Icc (0:ℝ) 1)
    (hw : 0 ≤ w) (ht : t ∈ Icc (0:ℝ) 1) :
    t*difference f h v w ≤ difference f h v (t*w) := by
  have hs := zero_le_one.trans (reach_bounds hh hv hw).1
  have hm := reach_mix hh hv hw ht
  have hp := zero_le_one.trans (reach_bounds hh hv (mul_nonneg ht.1 hw)).1
  have q := L.mono hp (hp.trans hm) hm
  have hc := L.convex.2 (show 0 ≤ 1+h by positivity) hs
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul] at hc
  unfold difference
  linarith only [hc,q]

theorem Leg.incr (hh : 0 < h) : 0 ≤ f (1+h)-f 1 :=
  sub_nonneg.mpr (L.mono (zero_le_one : (0:ℝ) ≤ 1) (show 0 ≤ 1+h by positivity)
    (le_add_of_nonneg_right hh.le))

theorem Leg.full (hh : 0 < h) (hv : v ∈ Ioo (0:ℝ) 1) (hw : 1-v ≤ w) :
    (1-v)*(f (1+h)-f 1) ≤ difference f h v w := by
  have he := seat_bounds hh (Ioo_subset_Icc_self hv)
  have hm := L.mono (zero_le_one.trans he.1) (zero_le_one.trans (he.1.trans he.2)) he.2
  have hc := L.convex.2 (zero_le_one : (0:ℝ) ≤ 1) (show 0 ≤ 1+h by positivity)
    (sub_nonneg.mpr hv.2.le) hv.1.le (by ring)
  simp only [smul_eq_mul] at hc
  rw [show (1-v)*1+v*(1+h)=1+h*v by ring] at hc
  rw [difference,capped hh hv.2 hw]
  linarith only [hm,hc]

theorem Leg.next (hh : 0 < h) (hv : v ∈ Icc (0:ℝ) 1) (hw : 0 ≤ w) :
    difference f h v w ≤ (1+h)*(f (1+2*h)-f (1+h))*w := by
  obtain ⟨h1,h2,h3⟩ := reach_bounds hh hv hw
  have hd : 1+h ≤ 1+2*h := by linarith
  have h4 := slope_step L.convex (zero_le_one.trans h1) h2 hd
  have h5 := L.mono (zero_le_one.trans (h1.trans h2))
    (zero_le_one.trans ((h1.trans h2).trans hd)) hd
  apply le_of_mul_le_mul_right _ hh
  unfold difference
  linarith only [h4,mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h5)]

end BOne.Gain
