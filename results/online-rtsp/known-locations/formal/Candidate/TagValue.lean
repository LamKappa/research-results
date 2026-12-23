import Candidate.PriceInput
namespace OnlineRTSP.Bit
open Stack Deterministic
variable {I J A : Type} {N : I→Nat} {s : I→Expr} {z : I→Record16} {p : I→Cash}
    {c : I→Halves} {clock : I→Rat} {a : I→Test} {loc : I→Point} {q : Index} {flag : I→Bool}

theorem Pocket.reserveBig (a : Board N s z) (b : Pocket N s p) (n : Nat) :
    Ready N s (fun i => (bigPrice n).value (z i) (p i)) := by
  have u : Ready N s (fun i => onLength (outside n)
      (⟨0,0,0,0,0,0,0,(p i).old,0,zeroP⟩:Record16)) :=
    (b.old.marked (outside n)).total
  apply ((a.R.const (3/2:Rat)).ratMul u).same
  intro i
  rw [bigPrice,fee_times,fee_sum]
  apply congrArg (fun x : Rat => 3/2*x)
  apply congrArg total
  funext j
  split
  · rw [fee_feature];rfl
  · exact (fee_zero ..).symm

theorem Board.part (a : Board N s z) (b : Pocket N s p) (k : Index) (q : Rat) (f : Bool) :
    Ready N s (fun i => (partPrice k q f).value (z i) (p i)) := by
  cases f
  · apply ((a.R.const (capRate q)).ratMul (b.old k)).same
    intro i;rw [partPrice,ite_eq_right (by decide : ¬false=true),oldTrial,fee_times,fee_feature];rfl
  · exact (a.install b k q).same (fun _ => (install_value ..).symm)

theorem Board.frontCost (a : Board N s z) (b : Pocket N s p) (k : Index) (q : Rat) (f : Bool) :
    Ready N s (fun i => (if f then graft k q else liveTrial k q).value (z i) (p i)) := by
  cases f
  · apply ((a.R.const (capRate q)).ratMul (b.fresh k)).same
    intro i;rw [ite_eq_right (by decide : ¬false=true),liveTrial,fee_times,fee_feature];rfl
  · exact (a.install b k q).same (fun _ => (install_value ..).symm)

theorem Board.gap (a : Board N s z) :
    Ready N s (fun i => geo (z i)) :=
  (((((a.V.ratSub ((a.R.const (1+alpha)).ratMul a.origin)).ratSub
    ((a.R.const alpha).ratMul a.x)).ratSub a.reserve).ratDiv
    (a.R.const alpha)).ratSub a.reserve).ratAdd a.y

theorem Board.second (a : Board N s z) (c : Ready N s clock) :
    Ready N s (fun i => usedDelay (z i) (clock i)) :=
  a.sigma.ratMax (a.gap.ratMax (c.ratSub a.F))

theorem rigid_all (h : Bounded N (fun i => weight (s i))) (l : List A) (p : I→A→Bool)
    (each : ∀ a,Ready N s (fun i => p i a)) :
    Ready N s (fun i => l.all (p i)) := by
  induction l with
  | nil => exact PT.const h (encode true)
  | cons a l ih => exact (each a).and ih

end OnlineRTSP.Bit

