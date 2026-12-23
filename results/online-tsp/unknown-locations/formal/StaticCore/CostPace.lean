import StaticCore.BitMasks
import StaticCore.GridWidth
namespace OnlineRTSP.Bit
open Stack Polytope
variable {I : Type} {n : I → Nat} {s : I → Expr} {k d : I → Nat} {R B C : I → Rat}

theorem Unary.part (h : Unary n s k) (u : Ready n s d) (lim : ∀ i, d i ≤ k i) :
    Unary n s d := by
  apply (h.asList.take u).same
  intro i;rw [List.take_replicate,Nat.min_eq_left (lim i)]

theorem Unary.sub (h : Unary n s k) (u : Ready n s d) :
    Unary n s (fun i => k i-d i) := h.part (h.value.sub u) (fun _ => Nat.sub_le ..)
theorem Unary.div (h : Unary n s k) (u : Ready n s d) :
    Unary n s (fun i => k i/d i) := h.part (h.value.div u) (fun _ => Nat.div_le_self ..)

theorem Ready.order (h : Ready n s R) :
    Unary n s (fun i => orderOf (R i)) := by
  have t := h.floor.posPart.digitCount.sub (h.const 1)
  exact t

theorem Ready.magnitude (h : Ready n s R) :
    Ready n s (fun i => Polytope.mag (R i)) := h.ratMax h.ratNeg

theorem Ready.radiusSq (h : Ready n s k) (g : Ready n s B) :
    Ready n s (fun i => Polytope.radiusSq (k i) (B i)) := h.ofNat.ratMul (g.ratMul g)

theorem Ready.root (h : Ready n s R) (g : Ready n s C) :
    Ready n s (fun i => rootScale (R i) (C i)) := by
  have t := (g.ratDiv (h.ratMul h)).order.div (h.const 2)
  exact ((h.const 2).ratMul t.powTwo.ofNat).ratMul h

theorem Ready.snap (h : Ready n s R) (g : Ready n s B) :
    Ready n s (fun i => Polytope.snap (R i) (B i)) :=
  (g.ratDiv h).floor.ofInt.ratMul h

theorem Ready.pace (h : Ready n s k) : Ready n s (fun i => Polytope.pace (k i)) :=
  (h.const 1).ratDiv ((h.const 2048).ratMul (h.ofNat.ratAdd (h.const 1)))

theorem Unary.tries (h : Unary n s k) (box : Ready n s B) (r : Ready n s R) :
    Unary n s (fun i => attempts (k i) (B i) (R i)) := by
  have unit : Unary n s (fun _ => 1) := h.asList.const [()]
  have constant : Unary n s (fun _ => 131072) := h.asList.const (List.replicate 131072 ())
  have ratio := (h.value.radiusSq box).ratDiv (r.ratMul r)
  have epochs := ((r.const 1).ratAdd ratio).order.plus unit
  exact ((constant.times (h.plus unit)).times epochs).times h

theorem bounded_sweep (h : Unary n s k) (box : Ready n s B) (r : Ready n s R) :
    Bounded n (fun i => sweepSize (k i) (B i) (R i)) := by
  have b := ((h.value.digits.plus box.ratBound).plus r.ratBound).plus (Bounded.const n 100)
  have z := ((Bounded.const n 131072).times (h.bound.plus (Bounded.const _ 1)))
  have t := (z.times (((Bounded.const _ 2).times b).plus (Bounded.const _ 5))).times h.bound
  have u := b.plus t
  exact ((Bounded.const _ 2).times u).plus (t.times ((Bounded.const _ 24).times u))

end OnlineRTSP.Bit
