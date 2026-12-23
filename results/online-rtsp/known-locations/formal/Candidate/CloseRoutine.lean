import Candidate.FinalVisible
import Candidate.FinalTime
namespace OnlineRTSP.Listing
open Network Enclose Geo

structure StartTail (J : Nat) where
  n : Nat
  data : Data n
  origin : Site n
  options : Alternates (Site n)
  visits : List (Listing.Station (Site n))
  time : Rat
  budget : Rat
  paidPath : Rat
  parts : Site n → List (Site n)
  se : List (Ball (Site n))
  fine : Stage (Site n)
  coarse : Stage (Site n)
  strict : Strict data
  static : Geometry (geometry data) (sites n) none se fine coarse (2*sparseFactor J)
  arranged : LocatedList (geometry data) (sites n) se coarse none parts visits
  allowed : Listing.Feasible visits budget 0
  path : data.dist none origin≤paidPath
  starts : 0≤time

namespace StartTail
variable {J : Nat} {g : Book}

def move (p : StartTail J) (f : Book) (π : Site p.n → Rat) :=
  walk f (geometry p.data) (sites p.n) π none p.visits p.origin p.time false p.budget 0

def complete (p : StartTail J) (f : Book) (π : Site p.n → Rat) :=
  finishing f (geometry p.data) (sites p.n) none π p.visits J p.options p.origin p.time false p.budget 0

def estimate (p : StartTail J) (f : Book) (r : Calendar p.n) :=
  let d := geometry p.data
  let line := lastPrice d (sites p.n) none p.visits (p.move f (reveal r)) J p.options
  let Z := excessLimit d none line p.paidPath (OPT p.data r) (p.time+p.budget)
  let price := sizeOfList p.visits-target (sizeOfList p.visits) p.budget 0 (lead p.visits)
  max (p.time+driveLength d p.origin none p.visits+p.budget) (OPT p.data r)+via d none none line+
    (price+Z+risk p.budget+leakage d p.parts p.visits)

theorem online (p : StartTail J) (f : ClosedBook g) :
    Drive.Online (fun π => (p.complete g π).2) :=
  finishing_known (d:=geometry p.data) f p.strict p.arranged.ok p.allowed none p.origin p.time false J p.options

theorem actual (p : StartTail J) (f : ClosedBook g) (r : Calendar p.n) :
    FinalCost (geometry p.data) none p.origin (reveal r) p.visits p.time
      (p.complete g (reveal r)) (p.estimate g r) :=
  finishing_actual p.options f p.strict p.arranged p.static all_sites p.allowed (dated_opt p.data r)
    p.path p.starts

theorem physical (p : StartTail J) (f : ClosedBook g) (π : Site p.n → Rat) :
    Drive.Runs (geometry p.data) π p.origin p.time (p.complete g π).2 none (p.complete g π).1 :=
  let a := execution (d:=geometry p.data) f p.strict p.arranged.ok p.allowed π none p.origin p.time false
  a.visits.1.thenRun (Drive.end_runs ..)

end StartTail
end OnlineRTSP.Listing
