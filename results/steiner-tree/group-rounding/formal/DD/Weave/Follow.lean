import DD.Weave.Port
import DD.Weave.Statement
namespace DD.Weave
open KSum Price Early Budget Twig Tile Tile.Kind
noncomputable section

def chosen (r : Role) :=
  if r.relay then if r.half then Order.half else Order.full
  else if r.need then Order.first else Order.idle

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {a : Job} {c : Site V} {t : BTree V} {w g d : ℝ}

namespace Both
variable (h : Both a)
include h
theorem choose (s : Bool) (n : ¬a.split) (e : ¬a.nearC a.way) :
    Order.route a s = if called a s then chosen a.toRole else Order.idle := by
  have y : ¬a.special := fun z => e (h.permitted z).2.2
  have bad : ¬a.typed := by simp [Job.typed,n]
  rw [Order.route,ite_eq_right bad,ite_eq_right y]
  change Order.pass (called a s) a.relay _ a.need _ = _
  cases m : called a s <;> simp [Order.pass,e,n,chosen]

omit h in
theorem around (s : Bool) (n : a.nearC a.way) (k : headAt a s ≠ C) :
    Order.route a s = if a.special then Order.side else Order.first := by
  have f := (uses_c n).2.1
  have e := different s k n
  unfold called at e
  simp [Order.route,f,e,Order.pass,n]

omit h in
theorem chosen_rate (r : Role) :
    (r.rate:ℝ) ≤ D*(chosen r).interest ∧
    ((chosen r).portion:ℝ) = channel r ∧ ¬(chosen r).limited := by
  by_cases z : r.relay
  · have a0 := share_limit _ z
    simp only [chosen,channel,ite_eq_left z]
    rw [Role.share] at a0 ⊢
    split <;> rename_i k
    · rw [ite_eq_left k] at a0
      exact ⟨a0,rfl,Bool.false_ne_true⟩
    · rw [ite_eq_right k] at a0
      exact ⟨a0,rfl,Bool.false_ne_true⟩
  rw [chosen,ite_eq_right z,channel,ite_eq_right z]
  split
  · simpa [Order.portion,Order.limited,Order.interest] using (Slot.rate_max r).2
  · rename_i y
    simp [Role.rate,y,Order.interest,Order.portion,Order.limited]

theorem funds_trans (t : Twins A c) (m : a.relay) :
    held A a.toRole c.tree c.w =
      a.share*Late.bulk A c.tree (if a.lo then 4 else 3) := by
  by_cases n : a.lo
  · rw [ite_eq_left n,(Slot.low_balance A c.tree c.w n).1,t.next,(Slot.lower n).2.2.2.2.1]
    simp
  · rw [ite_eq_right n]; exact h.full_cover m n ..
end Both

omit [DecidableEq V] in
theorem chosen_claim (r : Role) (t : BTree V) (w : ℝ) :
    (chosen r).scale t = 1 ∧ (chosen r).restored t w = 0 := by
  unfold chosen;split_ifs <;> simp [Order.scale,Order.claim,Order.restored]

namespace Prong
variable (h : Prong A c t w g)
include h
theorem travels (q : Both a) :
    channel a.toRole * Late.bulk A t 3 ≤ held A a.toRole c.tree c.w +
      (if a.relay then (e+e₃)*a.share*g else 0) := by
  rw [channel];split
  · rename_i r
    have lim : (3:ℕ) ≤ (if a.lo then 4 else 3) := by split <;> decide
    have v := h.travel lim (by split <;> decide)
    rw [q.funds_trans h.root r]
    linarith only [mul_le_mul_of_nonneg_left v (Slot.cap_rate a.toRole).1]
  · rw [zero_mul,add_zero];exact full_nn h.root.head.part _

theorem follows (q : Both a) :
    (a.rate:ℝ)*Late.distance c.tree ≤ tax a (face (Late.near t w) (slack t w)) g false +
      held A a.toRole c.tree c.w + (chosen a.toRole).credit A t + excess t.near w/10 := by
  obtain ⟨r,s,n⟩ := Both.chosen_rate a.toRole
  have u := mul_le_mul_of_nonneg_right r (Late.distance_nn h.child.legal)
  have f := h.closest_fee a.toRole
  have v := h.travels q
  have e0 : D ≤ 1/10 := by norm_num [D,e,δ,δ₃,Price.s]
  rw [Order.credit,Order.stack,ite_eq_right n,s,tax]
  simp only [Bool.false_eq_true,ite_false]
  linarith only [f,v,u,mul_le_mul_of_nonneg_right e0 (excess0 t.near w)]

theorem followed (q : Both a) (nc : ¬Late.cherry t) (d : ℝ) :
    (a.rate:ℝ)*Late.distance c.tree ≤ tax a (face (Late.near t w) (slack t w)) g false +
      held A a.toRole c.tree c.w + (chosen a.toRole).bill A t w d + excess t.near w/10 +
        rights t w d := by
  obtain ⟨f,g⟩ := chosen_claim a.toRole t w
  rw [Order.bill,ite_eq_right nc,f,g,add_zero,one_mul]
  linarith only [h.follows q]

theorem not_followed (d : ℝ) : 0 ≤ Order.idle.bill A t w d + rights t w d := by
  rw [Order.bill];split
  · exact add_nonneg (carry_ok h.child ‹_›) (le_max_left ..)
  · simp [Order.credit,Order.scale,Order.interest,Order.portion,Order.restored,Order.claim]

end Prong
end
end DD.Weave
