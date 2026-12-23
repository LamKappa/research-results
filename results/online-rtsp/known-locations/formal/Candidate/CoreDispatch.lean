import Candidate.RealDecision
import Candidate.DReserve
namespace OnlineRTSP.Controller
open Network Geo Deterministic
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

variable {g : Enclose.Book} {m : MapData n}

theorem remaining_ok (f : Enclose.ClosedBook g) (closed : entireD=true)
    (v : UnitInput m J) (sm : m.routeCost≤45/100) :
    ReturnRule J (remainingController J g) m := by
  refine ⟨fun _ _ _ h => meets v sm h f closed,?_⟩
  intro e r r' _ _ now seen atHome no no'
  have h := legal_choice v sm no
  have t := legal_choice v sm no'
  have eq := quay_same v sm seen atHome no
  rw [←eq] at t
  unfold remainingController
  rw [←eq]
  exact Advance.Dock.same_run h t f closed atHome (Drive.observance seen)

theorem paid_small (f : Enclose.ClosedBook g) (closed : entireD=true) (J : Nat) :
    SmallD J (firstRound J (remainingController J g)) :=
  fun _ v sm => (remaining_ok f closed v sm).done v sm

theorem pointwise (f : Enclose.ClosedBook g) (closed : entireD=true) (big : 77*epochs≤J) :
    PointwiseTarget (completeD J g) :=
  reduce_D (Controller.program J (unitD J g)) (SmallD.charge (paid_small f closed J) big f)

theorem finish (f : Enclose.ClosedBook g) (closed : entireD=true) (big : 77*epochs≤J)
    (p : Bit.AfterCode J (remainingController J g)) : DeterministicTheorem :=
  Bit.from_second (fun _ => remaining_ok f closed) p big f

end OnlineRTSP.Controller

