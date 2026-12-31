import DD.Weave.Crop
import DD.Weave.CarryMode
namespace DD.Weave
open KSum Early Tile Tile.Kind Price Budget Twig
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
   {c : Site V} {a : Job} {t : BTree V} {w g b : ℝ}

def port (a : Job) (c : Site V) (t : BTree V) (w : ℝ) :=
  let x := Late.near t w
  let v := slack t w
  (if a.relay then Price.e*a.share*top x v else 0) +
  (if a.hi then Price.e*min (13/20*c.rho) (ordinary c.left (face x v)) else 0)

def protectedValue (A : World V ι) (c : Site V) (t : BTree V) (a : Job) (g b : ℝ) :=
  b = 0 ∨ (a.lo ∧ e*t.near + b ≤ Late.bulk A c.tree 4 + carryFee A t + e*g)

namespace Prong
variable (h : Prong A c t w g)
include h

theorem selected (q : Both a) (m : a.relay) (z : Late.cherry t)
    (hb : protectedValue A c t a g b) :
    e*a.share*t.near + b ≤ held A a.toRole c.tree c.w + carryFee A t +
      e*a.share*g := by
  have base := h.reach z (by decide : 2≤3) (by decide)
  by_cases l : a.lo
  · obtain ⟨_,_,_,_,one,_⟩ := Slot.lower l
    rw [(Slot.low_balance A c.tree c.w l).1,h.root.next,one]
    simp only [Rat.cast_one,mul_one]
    rcases hb with rfl|v
    · rw [add_zero]
      exact h.reach z (by decide) (by decide)
    · exact v.2
  have zero := hb.resolve_right (fun x => l x.1)
  obtain ⟨u,v⟩ := Slot.cap_rate a.toRole
  have e0 := carry_ok h.child z
  rw [q.full_cover m l,zero]
  linarith only [mul_le_mul_of_nonneg_left base u,mul_le_of_le_one_left e0 v]

theorem base_fee (q : Both a) (z : Late.cherry t) (hb : protectedValue A c t a g b) :
    port a c t w + b ≤
      (if a.relay then e*a.share*g else 0) + held A a.toRole c.tree c.w +
        carryFee A t + e*excess t.near w := by
  have y := mul_nonneg e_pos.le (excess0 t.near w)
  rw [port]
  by_cases m : a.relay
  · have s : ¬a.hi := fun v => (Slot.high v).2.2.2.1 m
    have scale := Slot.cap_rate a.toRole
    have cost := h.selected q m z hb
    have cmp : top (Late.near t w) (slack t w) = t.near+excess t.near w := by
      linarith only [(arm_eq t w).2]
    rw [ite_eq_left m,ite_eq_right s,ite_eq_left m,cmp]
    linarith only [cost,mul_le_of_le_one_right y scale.2]
  have zero := hb.resolve_right (fun x => m (Slot.lower x.1).2.2.2.1)
  rw [ite_eq_right m,ite_eq_right m,zero,zero_add,add_zero,zero_add]
  split
  · rename_i hh
    rw [held,ite_eq_left hh];exact h.high_c z
  · exact add_nonneg (add_nonneg (full_nn h.root.head.part _) (carry_ok h.child z)) y

theorem pays_port (q : Both a) (z : Late.cherry t) (hb : protectedValue A c t a g b) :
    a.rate*Late.distance c.tree + port a c t w + b ≤
      tax a (face (Late.near t w) (slack t w)) g true + held A a.toRole c.tree c.w +
        carryFee A t + excess t.near w /10 := by
  have f := h.closest_fee a.toRole
  rw [Late.zero_first z,mul_zero,add_zero] at f
  rw [tax,ite_eq_left (show true=true from rfl),add_zero]
  have e0 : D+e ≤ 1/10 := by norm_num [D,δ,e,δ₃,s]
  linarith only [f,h.base_fee q z hb,mul_le_mul_of_nonneg_right e0 (excess0 t.near w)]

end Prong
end
end DD.Weave
