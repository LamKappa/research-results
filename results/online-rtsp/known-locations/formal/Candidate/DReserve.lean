import Candidate.FillProtocol
namespace OnlineRTSP.Controller
open Network Geo Deterministic
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

variable {m : MapData n} {g : Enclose.Book}

def remainingController (J : Nat) (g : Enclose.Book) : Plan 0 := fun m _ r =>
  (quay m J r).issue g (reveal r)

def unitD (J : Nat) (g : Enclose.Book) : Plan 0 :=
  byApproach J g (firstRound J (remainingController J g))

def completeD (J : Nat) (g : Enclose.Book) : Policy 0 := OnlineRTSP.normalized (Controller.program J (unitD J g))

theorem meets (v : UnitInput m J) (sm : m.routeCost≤45/100) (no : m.ready J r=false)
    (f : Enclose.ClosedBook g) (closed : entireD=true) :
    m.ride J r ((quay m J r).issue g (reveal r)) :=
  (legal_choice v sm no).ends f (dated_opt m.data r) closed

end OnlineRTSP.Controller

