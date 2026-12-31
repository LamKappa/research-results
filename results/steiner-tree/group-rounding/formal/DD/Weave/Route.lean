import DD.Weave.Plan
import DD.Weave.Choose
namespace DD.Weave
open KSum Price Twig Early Budget Tile Tile.Kind
noncomputable section

def headAt (a : Job) (side : Bool) : Kind := if side then a.j else a.i
def queueAt (a : Job) (side : Bool) : ℕ := if side then a.right else a.left
def called (a : Job) (side : Bool) := a.split || a.way == (if side then 1 else 0)
def push (r : Role) := r.relay && !r.half

structure Both (a : Job) : Prop where
  legal : Layout a
  left : a.i ≠ T

namespace Both
variable {a : Job} (h : Both a)
include h

theorem dual : ¬a.unary := fun d => h.left (beq_iff_eq.mp d)
theorem freeSlot : ¬a.delay := fun d => h.dual (h.legal.admitted d)

theorem sizes (s : Bool) (k : a.typed) : queueAt a s < 4 := by
  obtain ⟨p,q,_⟩ := h.legal.typed h.dual k
  cases s;exact p;exact q

theorem split (s : a.split) :
    a.relay ∧ ¬a.half ∧ a.i.plain ∧ a.j.plain := by
  have t := h.legal.coordinate h.dual
  have z : a.way = 2 := beq_iff_eq.mp s
  have r : a.dual := by
    by_contra u;rw [Role.coord,ite_eq_right u,z] at t
    omega
  simp only [Role.dual,Bool.and_eq_true] at r
  exact ⟨r.1.1.1,by intro u;have e := r.1.1.2;simp [u] at e,r.1.2,r.2⟩

theorem ordinary (k : ¬a.split) : a.way = 0 ∨ a.way = 1 := by
  have n := h.legal.coordinate h.dual
  have d : a.way ≠ 2 := mt beq_iff_eq.mpr k
  rw [Role.coord] at n
  split at n <;> omega

theorem permitted (u : a.special) :
    a.adjacent ∧ a.lo ∧ a.nearC a.way := by
  by_cases k : a.typed
  · have g := (h.legal.typed h.dual k).2.2
    rw [g] at u;contradiction
  have e := (h.legal.ordinary h.dual k).2.2 u
  simp only [Role.handler,Bool.and_eq_true] at e
  exact ⟨e.1.1,e.1.2,e.2⟩

theorem typeAt (s : Bool) (e : headAt a s ≠ C) : (headAt a s).plain := by
  have t : headAt a s ≠ T := by cases s;exact h.left;exact h.legal.inner
  cases f : headAt a s <;> first | exact (t f).elim | exact (e f).elim | rfl

omit h in
theorem different (s : Bool) (e : headAt a s ≠ C) (g : a.nearC a.way) :
    called a s = false := by
  simp only [Role.nearC,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at g
  cases s <;> simp only [headAt,Bool.false_eq_true,ite_false,ite_true] at e
  all_goals rcases g with ⟨k,x⟩|⟨k,x⟩ <;>
    first | exact (e x).elim | simp [called,Job.split,k]

theorem stamp_card (s : Bool) (e : headAt a s ≠ C) :
    a.badge s = (Order.route a s).badge (headAt a s) := by
  rw [Job.badge,Order.route]
  by_cases k : a.typed
  · rw [ite_eq_left k,ite_eq_left k]
    exact (Order.delay_tag _ _ (h.sizes s k)).symm
  rw [ite_eq_right k,ite_eq_right k]
  by_cases v : a.special
  · have m := different s e (h.permitted v).2.2
    unfold called at m
    simp only [v,ite_true,m,Bool.false_and,Bool.false_or,(h.permitted v).2.2]
    rfl
  · simp only [v]
    exact (Order.onTag (headAt a s) (called a s) a.relay (a.split || a.half) a.need
      (a.nearC a.way)).symm

theorem ready (s : Bool) {v : ℕ} (g : a.typed → queueAt a s = v) :
    (Order.route a s).ready v := by
  rw [Order.route]
  split
  · rename_i k
    have x := h.sizes s k
    have e := g k
    rw [←e]
    change (Order.send (queueAt a s)).ready (queueAt a s)
    have u : ∀ t : ℕ, t < 4 → (Order.send t).ready t := by
      intro t l
      have y : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
      rcases y with rfl|rfl|rfl|rfl <;> intro <;> rfl
    exact u _ x
  · unfold Order.pass
    split_ifs <;> simp [Order.ready,Order.queueId]

end Both
end
end DD.Weave
