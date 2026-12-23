import Candidate.DirectPrograms
namespace OnlineRTSP.Controller
open Network Geo Dilation
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

variable {g : Enclose.Book} {p : Plan 0} {q : Plan 256}

def byApproach (J : Nat) (g : Enclose.Book) (p : Plan 0) : Plan 0 :=
  fun m => if decide (m.routeCost≤45/100) then p m else long J g m

def byThreshold (q : Plan 256) : Plan 256 :=
  fun m => if decide (m.routeCost<3) then q m else wide m

def SmallD (J : Nat) (p : Plan 0) : Prop :=
  ∀ {n} (m : MapData n), UnitInput m J → m.routeCost≤45/100 → Point p m (219/100)
def SmallR (J : Nat) (q : Plan 256) : Prop :=
  ∀ {n} (m : MapData n), UnitInput m J → m.routeCost<3 → Average q m (213/100)

theorem SmallD.charge (a : SmallD J p) (big : 77*epochs≤J) (book : Enclose.ClosedBook g) :
    CoreD (program J (byApproach J g p)) := by
  apply core_point big
  intro n m h
  by_cases v : m.routeCost≤45/100
  · simpa only [Point,Covers,byApproach,v,decide_true,ite_true] using a m h v
  · simpa only [Point,Covers,byApproach,v,decide_false,Bool.false_eq_true,ite_false] using
      h.long book (by grind)

theorem SmallR.charge (a : SmallR J q) (big : 77*epochs≤J) :
    CoreR (program J (byThreshold q)) := by
  apply core_average big
  intro n m h
  by_cases v : m.routeCost<3
  · simpa only [Average,Covers,byThreshold,v,decide_true,ite_true] using a m h v
  · simpa only [Average,Covers,byThreshold,v,decide_false,Bool.false_eq_true,ite_false] using
      h.wide (by grind)

theorem d_program (g0 : Enclose.ClosedBook g)
    (cost : Bit.PricedCode J p (fun v => v≤45/100)) (big : 77*epochs≤J) :
    Bit.CoreProgram (program J (byApproach J g p)) :=
  Bit.PricedCode.selected (p:=byApproach J g p)
    (Bit.conditional_code (guard:=fun x => decide (x≤45/100)) (fun v => v.ratLe (v.const _))
    (fun _ h => of_decide_eq_true h) cost (Bit.long_priced g0)) big

theorem r_program (cost : Bit.PricedCode J q (fun v => v<3)) (big : 77*epochs≤J) :
    Bit.CoreProgram (program J (byThreshold q)) :=
  Bit.PricedCode.selected (p:=byThreshold q)
    (Bit.conditional_code (guard:=fun x => decide (x<3)) (fun v => v.ratLt (v.const _))
    (fun _ h => of_decide_eq_true h) cost Bit.wide_priced) big

theorem deterministic_reduction (h : SmallD J p)
    (cost : Bit.PricedCode J p (fun v => v≤45/100))
    (big : 77*epochs≤J) (g0 : Enclose.ClosedBook g) : DeterministicTheorem :=
  Bit.conclude_D (h.charge big g0) (d_program g0 cost big)

theorem randomized_reduction (h : SmallR J q)
    (cost : Bit.PricedCode J q (fun v => v<3))
    (big : 77*epochs≤J) : RandomizedTheorem :=
  Bit.conclude_R (h.charge big) (r_program cost big)

end OnlineRTSP.Controller

