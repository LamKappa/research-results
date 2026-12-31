import DD.Block.Rung
import DD.Weave.Paid
import DD.Block.Color

/-! Conditions forced by a small local margin. No promise on the
input tree, only an exhaustive split of the charges in (25). -/
namespace DD.Block
open KSum Price Early Twig Budget Weave Tile Tile.Kind
noncomputable section

theorem shape {x y z v q : ℝ}
    (h : (|x-2*z|+|y-x-z|+|v-z|+|q-z|)/3 < y/600) :
    0 < z ∧ z < x ∧ x < y ∧ 0 < v ∧
    |x-2*z| ≤ z/50 ∧ |y-3*z| ≤ z/50 ∧ |v-z| ≤ z/50 ∧
    (99/100*z ≤ (y-v)/2 ∧ (y-v)/2 ≤ 101/100*z) ∧ y ≤ 101/100*(z+x) := by
  have a := abs_nonneg (x-2*z)
  have b := abs_nonneg (y-x-z)
  have c := abs_nonneg (v-z)
  have d := abs_nonneg (q-z)
  have l1 := le_abs_self (x-2*z)
  have l2 := le_abs_self (y-x-z)
  have l3 := le_abs_self (v-z)
  have r1 := neg_le_abs (x-2*z)
  have r2 := neg_le_abs (y-x-z)
  have r3 := neg_le_abs (v-z)
  simp only [abs_le]
  repeat' apply And.intro
  all_goals linarith

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {t : BTree V} {z : V} {c : Site V} {p w : ℝ} {n : Note}

def outer (c : Site V) : Branch V := ⟨c.tree,c.w⟩
def rightHand (c : Site V) : Branch V := ⟨c.j,c.b⟩
def leftHand (c : Site V) : Branch V := ⟨c.i,c.a⟩

def Thin (A : World V ι) (p : ℝ) (c : Site V) (t : BTree V) (w : ℝ) (n : Note) :=
  (unaryCase A p c t w n).shapeError (ray c t w n) < Late.near t w/600

structure Normal (A : World V ι) (p : ℝ) (c : Site V) (z : V)
    (t : BTree V) (w : ℝ) (n : Note) : Prop where
  wire : Weave.Wire A c z t w
  thin : Thin A p c t w n

theorem noise_pos (r : Weave.Wire A c z t w) (p : ℝ) :
    0 ≤ noiseFee A p c t w := by
  have a : c.first ∈ A.U := r.head.part.left.rep
  have b : c.second ∈ A.U := r.head.part.right.rep
  have k := r.child.sub (hits t)
  have m := A.rates.toCover
  have z : 0 ≤ c.noise A (trigger t) :=
    add_nonneg (add_nonneg (Clock.pair_bounds m a b).1 (Clock.pair_bounds m a k).1)
      (Clock.pair_bounds m b k).1
  rw [noiseFee];split
  · exact mul_nonneg (mul_nonneg (by norm_num) z) (le_max_left ..)
  · exact le_rfl

namespace Normal
variable (q : Normal A p c z t w n)
include q

theorem flag : Signal.spreadFlag (unaryCase A p c t w n) := by
  by_contra h
  have e := q.thin
  rw [Thin,Job.shapeError,ite_eq_right h] at e
  change Late.near t w < _ at e
  linarith [Late.leg_nn q.wire.child.legal q.wire.length]

theorem notZero : n ≠ zero := by
  intro e
  have m := q.flag
  rw [e] at m
  simp [Signal.spreadFlag,Role.lo,Role.banded,unaryCase,zero] at m

theorem layer : tag A p c.tree = Z :=
  (Slot.lower ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp q.flag).1).1).1

theorem close :
    0 < c.z ∧ c.z < c.left ∧ c.left < Late.near t w ∧ 0 < slack t w ∧
    |c.left-2*c.z| ≤ c.z/50 ∧ |Late.near t w-3*c.z| ≤ c.z/50 ∧
    |slack t w-c.z| ≤ c.z/50 ∧
    (99/100*c.z ≤ face (Late.near t w) (slack t w) ∧
      face (Late.near t w) (slack t w) ≤ 101/100*c.z) ∧
    Late.near t w ≤ 101/100*(c.z+c.left) := by
  have v := q.thin
  rw [Thin,Job.shapeError,ite_eq_left q.flag] at v
  exact shape (q:=shortAngle c n) v

theorem shape_eq : c.i = .tip z ∧ c.j = t ∧ c.b = w := by
  refine q.wire.lone.resolve_right ?_
  rintro ⟨_,e,d⟩
  have eq : c.left = Late.near t w := by rw [Site.left,e,d];rfl
  exact q.close.2.2.1.ne eq

theorem stem : c.z = c.w := by
  rcases min_choice c.w c.left with e|e
  · exact e
  · exact False.elim (q.close.2.1.ne e)

theorem rung : Rung A (outer c) ⟨t,w⟩ := by
  obtain ⟨a,b,_,l,u,d,v,r,s⟩ := q.close
  have k : face (Late.near t w) (slack t w) = w := by
    have p := (arm_eq t w).1
    rw [exact_length (t:=t) (w:=w) l,add_zero] at p;exact p.symm
  rw [k] at r
  have x : (outer c).x = c.left := q.wire.head.sort
  have w0 : (outer c).w = c.z := q.stem.symm
  refine ⟨?_,q.wire.head.part,q.wire.child,lt_of_lt_of_eq a w0.symm,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨g,h,i⟩ := q.shape_eq
    have p : (outer c).v = z := by
      change c.tree.rep = z
      rw [q.wire.head.rep,Site.first,g];rfl
    have l : c.left = c.a := by simp [Site.left,g,BTree.near]
    exact ⟨c.v,by rw [p,x,l];change c.tree = _;rw [Site.tree,g,h,i]⟩
  · rw [x,w0];exact b.le
  · rw [x,w0];exact u
  · rw [w0];exact d
  · rw [w0];exact v
  · rw [w0];exact r
  · rw [Branch.length,Branch.length,w0,x];exact s

end Normal
end
end DD.Block
