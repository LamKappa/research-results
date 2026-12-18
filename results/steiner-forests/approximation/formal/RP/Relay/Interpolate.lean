import RP.Relay.Tree
namespace Relay

def mix (a x y : ℚ) := (1-a)*x+a*y

structure Unit (a : ℚ) : Prop where
  nn : 0 ≤ a
  le : a ≤ 1

theorem mixMono {a u v x y : ℚ} (ha : Unit a) (hu : u ≤ x) (hv : v ≤ y) :
    mix a u v ≤ mix a x y := by
  exact add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha.le))
    (mul_le_mul_of_nonneg_left hv ha.nn)

theorem mixSelf (a x : ℚ) : mix a x x = x := by unfold mix;ring
theorem mixLeft {a z x y : ℚ} (ha : Unit a) (hx : z ≤ x) (hy : z ≤ y) :
    z ≤ mix a x y := (mixSelf a z).symm.le.trans (mixMono ha hx hy)
theorem mixRight {a z x y : ℚ} (ha : Unit a) (hx : x ≤ z) (hy : y ≤ z) :
    mix a x y ≤ z := (mixMono ha hx hy).trans (mixSelf a z).le

theorem mixMin {a x y : ℚ} (ha : Unit a) (z : ℚ) :
    mix a (min x z) (min y z) ≤ min (mix a x y) z :=
  le_min (mixMono ha (min_le_left ..) (min_le_left ..))
    (mixRight ha (min_le_right ..) (min_le_right ..))

theorem mixMax {a x y : ℚ} (ha : Unit a) (z : ℚ) :
    max z (mix a x y) ≤ mix a (max z x) (max z y) :=
  max_le (mixLeft ha (le_max_left ..) (le_max_left ..))
    (mixMono ha (le_max_right ..) (le_max_right ..))

theorem mixExist {x y e : ℚ} (hl : x ≤ e) (hr : e ≤ y) :
    ∃ t, Unit t ∧ mix t x y = e := by
  rcases (hl.trans hr).eq_or_lt with eq|lt
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    unfold mix
    linarith
  · have hpos := sub_pos.mpr lt
    refine ⟨(e-x)/(y-x),⟨div_nonneg (sub_nonneg.mpr hl) hpos.le,
      (div_le_one hpos).mpr (by linarith only [hr])⟩,?_⟩
    unfold mix
    field_simp
    ring

namespace Reply

def between (a : ℚ) (j k : Reply) : Reply :=
  ⟨mix a j.v k.v,mix a j.l k.l,mix a j.t k.t⟩

theorem blend {a : ℚ} (ha : Unit a) {j k : Reply} (hj : j.ok) (hk : k.ok) :
    (between a j k).ok := by
  obtain ⟨j0,j1,j2,j3,j4,j5⟩ := hj
  obtain ⟨k0,k1,k2,k3,k4,k5⟩ := hk
  exact ⟨mixLeft ha j0 k0, mixRight ha j1 k1, mixLeft ha j2 k2, mixRight ha j3 k3,
    mixLeft ha j4 k4,mixMono ha j5 k5⟩
end Reply
namespace Box
open Reply

variable {a x y : ℚ} {j k : Reply} {m : Box}

theorem sing_affine (m : Box) (a : ℚ) (j k : Reply) :
    m.sing (between a j k) = mix a (m.sing j) (m.sing k) := by
  simp only [sing,between,mix]; ring

theorem dbl_affine (m : Box) (a : ℚ) (j k : Reply) :
    m.dbl (between a j k) = mix a (m.dbl j) (m.dbl k) := by
  simp only [dbl,between,mix]; ring

theorem floor_concave (m : Box) (ha : Unit a) (j k : Reply) :
    mix a (m.floor j) (m.floor k) ≤ m.floor (between a j k) := by
  rw [floor, floor, floor, m.sing_affine, m.dbl_affine]
  exact le_min (mixMono ha (min_le_left ..) (min_le_left ..))
    (mixMono ha (min_le_right ..) (min_le_right ..))

theorem grant_affine (m : Box) (o : Bool) (a x y : ℚ) :
    m.grant o (mix a x y) = mix a (m.grant o x) (m.grant o y) := by
  cases o <;> simp [grant,mix]
  ring

theorem standard_convex (hl : m.legal) (ha : Unit a) (x y : ℚ) :
    m.standard (mix a x y) ≤ mix a (m.standard x) (m.standard y) := by
  have hd := hl.2.2.2.1.trans hl.2.2.2.2.1
  have he : L-h*(m.el+mix a x y) = mix a (L-h*(m.el+x)) (L-h*(m.el+y)) := by
    unfold mix; ring
  unfold standard
  rw [he]
  have ht := mul_le_mul_of_nonneg_left
    (mixMax (x:=L-h*(m.el+x)) (y:=L-h*(m.el+y)) ha 0) (le_min hd zero_le_one)
  unfold mix at *
  linarith only [ht]

theorem slot_nn (hl : m.legal) : 0 ≤ m.slot :=
  div_nonneg (mul_nonneg Qpos.le hl.2.2.2.1) (by norm_num)

end Box
end Relay

