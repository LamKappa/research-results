import Candidate.ReturnToData
import Candidate.ScaledGeometry
import Candidate.SetupMachine
import Candidate.FlatPolicy
namespace OnlineRTSP.Controller
open Network Geo Dilation
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

structure MapData (n : Nat) where
  data : Data n
  balls : List (Ball (Site n))
  start : Stage (Site n)
  stop : Stage (Site n)
  line : List (Site n)

def make (d : Data n) (J : Nat) : MapData n :=
  let a := geometry d
  let p := choosePair a (sites n) none J
  ⟨d,seeds a (sites n) (sparseFactor J),p.1,p.2,initialOrder a (sites n) none J⟩

namespace MapData
variable {m : MapData n}

def price (m : MapData n) := totalPrice (geometry m.data) (sites n) m.balls m.stop
def routeCost (m : MapData n) := via (geometry m.data) none none m.line

structure Correct (m : MapData n) (J : Nat) : Prop where
  geom : Geometry (geometry m.data) (sites n) none m.balls m.start m.stop (2*sparseFactor J)
  near : Near (geometry m.data) (backbone (geometry m.data) (sites n) m.balls m.stop none)
    none m.line

theorem constructed (d : Data n) (enough : 77*epochs≤J) : Correct (make d J) J := by
  have a := prepare (geometry d) (Bit.unique_sites n) (o:=none) (.head _) J enough
  exact ⟨a,a.near_full⟩

theorem price_nonneg (m : MapData n) : 0≤m.price := by
  have x := sumOn_mono (labelList m.balls m.stop) (f:=fun _ => 0)
    (g:=muAt (geometry m.data) (sites n) m.balls m.stop)
    (fun _ _ => Price.nonnegative all_sites ((Bit.unique_sites n).filter _) _)
  rw [sumOn_constant,Rat.mul_zero] at x
  exact x

def scaled (m : MapData n) (k : Rat) (pos : 0<k) : MapData n :=
  ⟨convert k pos m.data,m.balls.map (expand k),Dilation.shift k m.start,
    Dilation.shift k m.stop,m.line⟩

theorem valid_scaled (h : m.Correct J) (p : 0<k) (one : k*m.price=1) :
    (m.scaled k p).Correct J ∧ (m.scaled k p).price=1 ∧
    (m.scaled k p).routeCost=k*m.routeCost := by
  obtain ⟨geometry,total,near⟩ := Dilation.normalized h.geom all_sites
    (scales m.data p) one h.near
  exact ⟨⟨geometry,near⟩,total,(scales m.data p).length_eq _ _⟩

def waitAll (m : MapData n) (π : Site n→Rat) :=
  lastSweep (geometry m.data) (sites n) m.balls m.stop none m.line π

theorem wait_known (m : MapData n) : Drive.Online (fun π => (m.waitAll π).2) :=
  last_known _ _ _ _ _ all_sites

theorem wait_ok (h : m.Correct J) (z : ZeroWork m.data)
    (e : m.price=0 ∨ 3*m.price≤m.routeCost) (r : Calendar n) :
    let out := Drive.issue (m.waitAll (reveal r)).2
    Good m.data r out ∧ makespan m.data out≤213/100*OPT m.data r :=
  fallback_works h.geom z h.near e

end MapData

end OnlineRTSP.Controller

