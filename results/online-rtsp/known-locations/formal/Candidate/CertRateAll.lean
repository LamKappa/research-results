import Candidate.CertRate00
import Candidate.CertRate01
import Candidate.CertRate02
import Candidate.CertRate03
import Candidate.CertRate10
import Candidate.CertRate11
import Candidate.CertRate12
import Candidate.CertRate13
import Candidate.CertRate20
import Candidate.CertRate21
import Candidate.CertRate22
import Candidate.CertRate23
import Candidate.CertRate30
import Candidate.CertRate31
import Candidate.CertRate32
import Candidate.CertRate33
import Candidate.CertRate40
import Candidate.CertRate41
import Candidate.CertRate42
import Candidate.CertRate43
namespace OnlineRTSP.HeadRule.Certificate
open Bernstein
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def schedules : Nat → Nat → Sheet
  | 0, 0 => cell1
  | 0, 1 => cell133
  | 0, 2 => cell224
  | 0, 3 => cell347
  | 1, 0 => cell415
  | 1, 1 => cell1857
  | 1, 2 => cell4787
  | 1, 3 => cell7145
  | 2, 0 => cell7686
  | 2, 1 => cell8013
  | 2, 2 => cell8634
  | 2, 3 => cell9806
  | 3, 0 => cell9942
  | 3, 1 => cell10691
  | 3, 2 => cell11514
  | 3, 3 => cell15196
  | 4, 0 => cell16866
  | 4, 1 => cell17534
  | 4, 2 => cell18776
  | 4, 3 => cell24605
  | _, _ => .stop none none

theorem covered : AllCovered schedules := by
  intro i j hi hj
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  have w : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> rcases w with rfl|rfl|rfl|rfl
  · exact area00
  · exact area01
  · exact area02
  · exact area03
  · exact area10
  · exact area11
  · exact area12
  · exact area13
  · exact area20
  · exact area21
  · exact area22
  · exact area23
  · exact area30
  · exact area31
  · exact area32
  · exact area33
  · exact area40
  · exact area41
  · exact area42
  · exact area43

theorem verified {p X : Rat} (r : Region p X) : ¬Failure p X 0 0 := no_failure covered r
end OnlineRTSP.HeadRule.Certificate
