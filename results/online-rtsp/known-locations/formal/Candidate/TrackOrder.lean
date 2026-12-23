import Candidate.RecordedAction
namespace OnlineRTSP.Bit
open Stack Deterministic
variable {I J A : Type} {N : I→Nat} {s : I→Expr} {z : I→Record16} {p : I→Cash}
    {c : I→Halves} {clock : I→Rat} {a : I→Test} {loc : I→Point} {q : Index} {flag : I→Bool}

theorem Pocket.site (b : Pocket N s p) (t : Option Index) :
    Ready N s (fun i => localCash (p i) t) := by
  cases t with
  | none => exact (b.old 0).const 0
  | some j => exact b.fresh j

theorem Pocket.publicAt (b : Pocket N s p) (t : Option Index) :
    Pocket N s (fun i => ⟨(p i).old,fun _ => localCash (p i) t,(p i).reserve⟩) :=
  ⟨b.old,fun _ => b.site t,b.held⟩

theorem Board.visitSite (a : Board N s z) (b : Pocket N s p) (child : Children N s c)
    (deck : List Action) (o : List Nat) (x : Option Index) :
    Listed N s (fun i => trialHere (z i) (p i) (c i) deck o x) := by
  unfold trialHere onSite
  apply listed_find a.F.input
  intro t _
  exact (a.for_action (b.publicAt x) child (b.heard o x) t).tested a

theorem Board.visitEach (a : Board N s z) (b : Pocket N s p) (child : Children N s c)
    (deck : List Action) (o : List Nat) (l : List (Option Index)) :
    Listed N s (fun i => Deterministic.visit (z i) (p i) (c i) deck o l) := by
  induction l with
  | nil => exact listed_const a.F.input none
  | cons x l ih =>
    have u := (a.visitSite b child deck o x).pair ih
    apply (u.map (fun pair => match pair.1 with
      | some j => some j
      | none => pair.2)).same
    intro i;rw [Deterministic.visit];dsimp only;cases trialHere (z i) (p i) (c i) deck o x <;> rfl

theorem Board.propose (a : Board N s z) (b : Pocket N s p) (child : Children N s c)
    (req : Request) (o : List Nat) :
    Listed N s (fun i => stationPlan req o (z i) (p i) (c i)) := by
  unfold stationPlan
  cases access req o with
  | none => exact listed_const a.F.input none
  | some w => exact a.visitEach b child (deck req w) o (timetable o)

end OnlineRTSP.Bit

