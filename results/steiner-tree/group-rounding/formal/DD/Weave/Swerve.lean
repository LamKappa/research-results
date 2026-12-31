import DD.Weave.Reverse
import DD.Weave.Start

namespace DD.Weave
open Price Twig KSum Budget Tile Tile.Kind Early
noncomputable section

theorem plain_active {k : Kind} (p : k = N ∨ k = Z) : k.plain := by
  rcases p with e|e <;> subst k <;> rfl

theorem swerve_real {s b x y z w q L : ℝ} (bn : 0 ≤ b) (m : b ≤ s) (f : b ≤ Price.turn')
    (x0 : 0 ≤ x) (zw : z ≤ w)
    (ok : q ≤ max 0 (w+x-L)) :
    b * min x (max 0 (y-x-2*z+q)) ≤
      s * min x (max 0 (y-w-L)) + b*max 0 (L-(w+x)) + 2*Price.turn'*(w-z) := by
  have pos : 0 ≤ max 0 (L-(w+x)) + 2*(w-z) := by
    linarith [le_max_left 0 (L-(w+x))]
  have dif : y-x-2*z+q ≤ y-w-L+(max 0 (L-(w+x)) + 2*(w-z)) := by
    rcases max_choice 0 (w+x-L) with e|e <;>
      linarith [le_max_left 0 (L-(w+x)),le_max_right 0 (L-(w+x))]
  have clip := (min_le_min le_rfl (max_le_max le_rfl dif)).trans
    (clipping _ x _ pos)
  have price := mul_le_mul_of_nonneg_left clip bn
  have trade := mul_le_mul_of_nonneg_right m (le_min x0 (le_max_left 0 (y-w-L)))
  have grow := mul_le_mul_of_nonneg_right f (sub_nonneg.mpr zw)
  linarith only [price,trade,grow]

variable {V ι : Type} [DecidableEq V] {A : World V ι} {c : Site V}
  {t : BTree V} {w L p : ℝ} {z : V} {n : Note}

namespace Wire
variable (h : Wire A c z t w)
include h

theorem swerve (p0 : InBand p) (u : Legal A p c.tree c.w L n) :
    let a := unaryCase A p c t w n
    let b := ray c t w n
    (if a.lo then Price.turn' else Price.turn) * min b.x (max 0 (b.g-2*b.z+b.q)) ≤
      Late.slope (A.rate c.tree)*Late.cap c.tree c.w L + outsideLoss A p c L n +
        2*Price.turn'*over c.left c.w := by
  intro a b
  have cp := plain_active (show tag A p c.tree = N ∨ tag A p c.tree = Z from (h.legal u).parent)
  have rate := carrier_visits h.head.part p0 n
  have g : shortAngle c n ≤ max 0 (c.w+c.left-L) := by
    have z := (sub_nonneg.mp (drops h.head u).1).trans u.2.1
    rw [Late.near,h.head.sort] at z
    exact z
  rw [h.cover_cap,outsideLoss,bulkLoss,ite_eq_left cp,show Late.near c.tree c.w = c.w+c.left by rw [Late.near,h.head.sort],←(extra_slice h.head).1]
  exact swerve_real (y:=Late.near t w) (b:=chargeAt (tag A p c.tree) n) (by unfold chargeAt;split <;> norm_num [Price.turn',Price.turn])
    rate (rate.trans (Late.slope_floor _).2) h.head.x0 (min_le_left ..) g

theorem far_loss (p : ℝ) (k : Note) :
    bulkLoss (tag A p t) k t w (mate c) ≤ Price.turn'*(mate c-c.left) :=
  (cash_high t k w _).2.trans (mul_le_mul_of_nonneg_left
    (max_le (sub_nonneg.mpr h.shape.1) (sub_le_sub_left h.close _)) (by norm_num [Price.turn']))

end Wire
end
end DD.Weave
