import Candidate.MarketGate
import Candidate.DirectLines
import Candidate.LongProgram
namespace OnlineRTSP.Bit
open Stack Network Geo Dilation Controller
variable {I A : Type} {N n : I → Nat} {s : I → Expr} {m : ∀ i, MapData (n i)}
    {d : ∀ i, Data (n i)} {r : ∀ i, Calendar (n i)} {k u : I → Rat} {J : Nat}

theorem long_priced {g : Enclose.Book} (f : Enclose.ClosedBook g) :
    PricedCode J (Controller.long J g) (fun _ => True) := by
  intro I N n s m r e h dates _ _ units _
  exact (h.raw.longFinish h.high h.root h.line dates f
    (fun i => (units i).strict)
    (lower:=fun i => (m i).start) (J:=J) (fun i => (units i).proper.geom)
    (fun i => (units i).proper.near)).snd

theorem wide_priced : PricedCode J Controller.wide (fun _ => True) := by
  intro I N n s m r e h dates _ _ _ _
  exact (h.waitAll dates).snd

theorem conditional_code {b : Nat} {guard : Rat → Bool} {p q : Controller.Plan b}
    {test : Rat → Prop} (gate : ∀ {I : Type} {N : I → Nat} {s : I → Expr} {x : I → Rat},
      Ready N s x → Ready N s (fun i => guard (x i)))
    (chosen : ∀ x, guard x=true → test x)
    (pass : PricedCode J p test) (alt : PricedCode J q (fun _ => True)) :
    PricedCode J (fun m => if guard m.routeCost then p m else q m) (fun _ => True) := by
  intro I N n s m r e h dates coin ok spec _
  have g := gate h.routeCost
  apply PT.ite (b:=fun i => guard (m i).routeCost) g
  · let F := {i // guard (m i).routeCost=false}
    let f : F → I := Subtype.val
    have c := alt (fun j => e (f j)) (h.reindex f)
      (r:=fun j => r (f j)) (dates.pull f (PT.id (h.line.input.reindex f)))
      (coin.reindex f) (fun _ => ok _) (fun _ => spec _) (fun _ => trivial)
    exact c.code.same (fun j => by simp only [f,j.property,Bool.false_eq_true,ite_false];rfl)
  · let F := {i // guard (m i).routeCost=true}
    let f : F → I := Subtype.val
    have c := pass (fun j => e (f j)) (h.reindex f)
      (r:=fun j => r (f j)) (dates.pull f (PT.id (h.line.input.reindex f)))
      (coin.reindex f) (fun _ => ok _) (fun _ => spec _) (fun j => chosen _ j.property)
    exact c.code.same (fun j => by simp only [f,j.property,ite_true];rfl)

end OnlineRTSP.Bit

