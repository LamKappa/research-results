import Candidate.TriggerPoint
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} [DecidableEq V]

structure Dock (V : Type) where
  d : Space V
  pool : List V
  seeds : List (Geo.Ball V)
  early : Geo.Stage V
  late : Geo.Stage V
  o : V
  J : Nat
  time : Rat
  done : List V
  left : V→List V
  launch : Launch
  loop : List V
  choice : V×Route.Plan V
  delay : Rat

structure Decision (V : Type) where
  test : Test
  head : Bool
  lots : V→Lot
  pre : List V
  cleared : List V
  line : List V
  trial : V→List V×List V
  pivot : V
  distance : Rat

namespace Dock
def X (m : Dock V) := Geo.activePoints m.d m.pool m.seeds m.late m.o m.done
def rings (m : Dock V) := Geo.collectLeft m.d m.seeds m.late m.left
def parts (m : Dock V) := Geo.partsAt m.d m.pool m.seeds m.late
def groups (m : Dock V) := Geo.reportAt m.d m.pool m.seeds m.late m.o m.done m.left
def P (m : Dock V) := Geo.frontMap m.X m.o m.choice.2.1
def Q (m : Dock V) := Geo.backMap m.X m.choice.1 m.choice.2.1
def alternatives (m : Dock V) := Geo.heldRoutes m.loop m.choice.1 m.choice.2.1
def offer (m : Dock V) := Geo.submit m.d m.groups m.choice
def status (m : Dock V) := HeadRule.status m.launch m.offer m.delay
def overhead (m : Dock V) (a : Decision V) := extraPaid m.d a.cleared a.lots a.trial
def before (m : Dock V) (a : Decision V) (tag : V→Bool) :=
  beforeWork m.d m.done a.cleared m.rings tag a.lots a.trial
def slow (m : Dock V) (a : Decision V) (tag : V→Bool) :=
  handover m.time a.distance m.X (m.before a tag)
def preRun (m : Dock V) (a : Decision V) (tag : V→Bool) :=
  column m.d (m.before a tag) a.pivot m.o m.time a.pre
def stops (m : Dock V) (a : Decision V) (tag : V→Bool) :=
  jobs a.lots (m.overhead a) (updated m.done m.X tag) (nextRing a.cleared a.trial) a.line
def cash (m : Dock V) (a : Decision V) := budget a.lots (m.overhead a) m.X m.status a.test
def ending (m : Dock V) (g : Enclose.Book) (a : Decision V) (tag : V→Bool) (r : V→Rat) :=
  HeadRule.completeRun g m.d m.pool r m.o (m.stops a tag) a.pivot (m.slow a tag) (m.cash a)
    a.head m.J m.alternatives
def execute (m : Dock V) (g : Enclose.Book) (a : Decision V) (tag : V→Bool) (r : V→Rat) :=
  let b := m.ending g a tag r
  (b.1,(m.preRun a tag).2++b.2)

structure Starts (m : Dock V) (r : V→Rat) (C : Rat) : Prop where
  metric : Geo.Geometry m.d m.pool m.o m.seeds m.early m.late (2*Geo.sparseFactor m.J)
  all : ∀ v,v∈m.pool
  strict : ∀ x y,m.d.d x y=0→x=y
  old : Geo.Outstanding m.d m.pool m.seeds m.late m.o m.done m.left
  released : ∀ x∈m.done,r x≤m.time
  once : m.done.Nodup
  began : m.time=Geo.trigger m.launch
  positive : 0≤m.time
  launchNN : 0≤m.launch.x
  lower : 1+m.launch.x≤staticAllowance*C
  upper : m.launch.length≤m.launch.x-m.launch.y
  paid : m.delay≤baseGap m.launch.x C+100*slackCost C
  near : Geo.Near m.d m.X m.o m.loop
  length : via m.d m.o m.o m.loop=m.launch.length
  selected : Route.Routing m.X (Geo.remotes m.d m.pool m.seeds m.late m.o r m.time)
    m.o m.choice.1 m.choice.2.1
  given : Geo.Explicit m.choice.2.1 m.pool (Geo.project m.d m.seeds m.late m.o) m.done r m.time

structure Funded (m : Dock V) (r : V→Rat) (a : Decision V) : Prop where
  route : Bridge m.d m.o m.offer a.test.entry m.X a.pre a.cleared a.line a.pivot a.distance
  order : Apportion m.d m.X a.cleared a.line m.parts m.rings a.lots a.trial
  prices : Issued a.lots m.X m.status a.test a.head
  first : FirstBill a.lots m.X a.line a.test
  deferred : supportedDelay m.d m.pool m.seeds m.late m.o r m.time m.done m.left
    m.launch m.offer m.delay a.test.entry

end Dock

end OnlineRTSP.Advance

