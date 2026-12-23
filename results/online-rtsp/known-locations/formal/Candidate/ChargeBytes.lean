import Candidate.CostCurve
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic 
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}


theorem Ready.tailRatioAt (a : Ready N s p) (l : Ready N s X) (c : Code) :
    Ready N s (fun i => c.tail (p i) (X i)) := by
  have B := a.ratSub ((a.portion l c).ratMul l)
  have Y := (a.const 1).ratSub l
  have m := Y.ratEq (a.const 0)
  apply (m.ite (a.const c.t) ((B.defray Y).ratDiv Y)).same
  intro i;simp only [decide_eq_true_eq,Code.tail]

theorem Ready.slopeAt (a : Ready N s p) (j : Nat) :
    Ready N s (fun i => slopeOf j (p i)) := by
  by_cases e : j=7
  · simp only [slopeOf,ite_eq_left e];exact a.const _
  · simp only [slopeOf,ite_eq_right e];exact (a.const (row j).price).ratMul a

theorem Ready.carryAt (a : Ready N s p) (B : Ready N s b)
    (Y : Ready N s y) (j : Nat) :
    Ready N s (fun i => carryPrice j (p i) (b i) (y i)) := by
  have C := B.defray Y
  by_cases e : j=7
  · simp only [carryPrice,ite_eq_left e];exact C.ratSub B
  · simp only [carryPrice,ite_eq_right e]
    exact (C.ratSub (Y.ratMul (a.expenseAt (a.const 0) j))).ratSub
      ((a.slopeAt j).ratMul (B.ratSub C))

theorem Ready.pushPrice (m : Ready N s x) (c : Code) :
    Ready N s (fun i => Refill.shareBefore (x i) c.a c.sign) := by
  by_cases e : c.sign=true
  · simp only [Refill.shareBefore,ite_eq_left e];exact m.ratSub (m.const c.a)
  · simp only [Refill.shareBefore,ite_eq_right e];exact m.const _

theorem Ready.lossAt (a : Ready N s q) (b : Ready N s w) (c : Code) :
    Ready N s (fun i => Refill.chargeLine (q i) c.a c.omega (w i)) := by
  by_cases e : c.a=0
  · simp only [Refill.chargeLine,ite_eq_left e];exact a.normalRate.ratMul b
  · simp only [Refill.chargeLine,ite_eq_right e]
    let P := Refill.power c.a
    have z := (a.const (2*(1-(1-c.a)*c.omega)/(P+2*(1-P)*c.omega))).ratAdd
      ((a.const (Refill.lineSlope P c.a c.omega)).ratMul ((a.const c.omega).ratSub b))
    exact (((a.const (2+c.a)).ratMul a).ratSub (a.const c.a)).ratSub
      ((a.ratSub (a.const (1-P))).ratMul z)

theorem Ready.sellAt (a : Ready N s p) (prev : Ready N s h) (l : Ready N s X) (v : Ready N s w)
    (c : Code) :
    Ready N s (fun i => saleQuote c.j (p i) (h i) (X i) (w i)
        (c.q (p i) (X i)) (c.tail (p i) (X i)) c.a c.omega c.sign) := by
  have q0 := a.portion l c
  have y := (a.const 1).ratSub l
  have k := a.tailRatioAt l c
  have t := k.carryAt (a.ratSub (q0.ratMul l)) y c.j
  have earned := l.ratMul (q0.ratSub (q0.lossAt v c))
  have M := (k.slopeAt c.j).pushPrice c
  exact (t.ratAdd earned).ratAdd (M.ratMul (prev.ratAdd (l.ratMul (v.ratSub q0))))

theorem Ready.codeValue (a : Ready N s p) (prev : Ready N s h) (l : Ready N s X)
    (v : Ready N s w) (c : Code) :
    Ready N s (fun i => c.value (p i) (h i) (X i) (w i)) := by
  have g := a.valueAt prev l
  have u := a.delayValue prev l c.j c.sign
  have d := a.chordAt l (a.portion l c) v
  have t := a.sellAt prev l v c
  simp only [Code.value]
  by_cases h0 : c.tag=0
  · simp only [ite_eq_left h0];exact g c.j
  by_cases h1 : c.tag=1
  · simp only [ite_eq_right h0,ite_eq_left h1];exact u
  by_cases h2 : c.tag=2
  · simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_left h2];exact prev
  by_cases h3 : c.tag=3
  · simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_left h3];exact g 6
  simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3]
  by_cases h4 : c.tag=4
  · simp only [ite_eq_left h4];exact d
  · simp only [ite_eq_right h4];exact t

end OnlineRTSP.Bit

