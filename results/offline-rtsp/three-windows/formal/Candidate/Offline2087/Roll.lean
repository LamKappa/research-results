import Candidate.Offline2087.RemoveHidden
import Candidate.Offline2087.MainGraph
import Candidate.Offline2087.ReturnWitness

namespace Offline2087
open OnlineRTSP OnlineRTSP.Network Quota Color Channel Circle Island

/-- One common body for the ordinary-tour fallback and the main circuit.
The input is a closed route, before rotation, with actual cost ρ*h. -/
structure Roll (C V : Type) where
  b : Town C V
  central : V → Bool
  entry : V
  road : List V
  ρ : Rat
  h : Rat
  s : Rat
  prior : Paint C V
  slack : Rat
  extra : Rat
  K : Nat

namespace Roll
variable {C V : Type} [DecidableEq V] [DecidableEq C] (r : Roll C V)
def home := r.b.anchor r.b.axis.late
def visits := Orbit.list r.b.d r.ρ 0 r.entry r.road
def point (t : Cell) (p : Orbit.VisitAt V) := (p.1,atPhase r.h p.2 t+r.s)
def adjust (t : Cell) := (Orbit.rotate r.h (mid t) r.visits).map (fun p => (p.1,p.2+r.s))
def delay (i : C) := max 0 (r.b.axis.left i-r.s)
def mesh := cuts r.h (r.visits.map Prod.snd) (r.b.axis.labels.map r.delay)
def cells := Circle.cells 0 r.h r.mesh
def stages (t : Cell) := Orbit.rides r.b.axis r.b.anchor (r.adjust t)
def caseOf (t : Cell) : Recovery C V :=
  ⟨r.b.sys.vs,r.b.axis,r.home,r.b.first,r.b.marks,r.stages t,r.central,r.b.d⟩
def limit := (1-r.s)*(1-r.s)/(2*r.h)
def budget := r.K+4*r.b.sys.vs.length+1

structure Base : Prop where
  good : r.b.Ready
  contains : ∀ i, ∀ x ∈ r.b.marks i, r.central x=true
  route : ∀ x, r.central x=true → x ∈ r.entry::r.road
  charged : via r.b.d r.entry r.entry r.road≤r.h+r.extra
  priorOK : Paint.Loops r.b.axis r.b.marks r.prior
  early : ∀ x, r.central x=false →
    ∃ i, r.b.live i=true ∧ r.b.number x≤r.b.axis.rank i ∧ x ∈ offered r.b.marks r.prior i
  paid : ∀ i, Paint.bill r.b.axis r.b.d r.prior i ≤ max 0 (r.s-r.b.axis.left i)+r.slack
  time : 0≤r.s

structure Long : Prop extends r.Base where
  modest : r.s<1
  room : 1-r.s≤r.h
  ge : 1≤r.ρ
  price : r.ρ*r.h=via r.b.d r.entry r.entry r.road

structure Compared (g : Paint C V) (claim : V → C) : Prop where
  odd : ∀ i x, Network.odd x (g i)=true → x ∈ r.b.marks i
  linked : ∀ i, attached (r.b.marks i) (g i)
  service : ∀ x, x ∈ offered r.b.marks g (claim x)
  opens : ∀ x, r.b.live (claim x)=true
  late : ∀ x, r.b.number x≤r.b.axis.rank (claim x)
  length : ∀ i, (g i).length≤r.K
  cost : ∀ i, sumOn (g i) (fare r.b.d)≤r.b.sys.budget i

variable {r} {t : Cell} {x : V} {i : C}
theorem Base.latest (h : r.Base) : r.b.live r.b.axis.late=true :=
  (h.good.axis.clock (x:=1) (by decide)).1
theorem Base.here (h : r.Base) : r.home ∈ r.b.marks r.b.axis.late :=
  h.good.present _ h.latest
theorem Base.center (h : r.Base) : r.central r.home=true := h.contains _ _ h.here
theorem Base.recovery (h : r.Base) (t : Cell) : (r.caseOf t).Valid :=
  ⟨h.good.full,h.good.schedule.data.vs_clean,h.good.axis,h.good.priority,h.center,h.here⟩

theorem Long.pos (h : r.Long) : 0<r.h := by have := h.modest;have := h.room;grind
theorem Long.orbit (h : r.Long) : Orbit.CirclePath r.b.d r.ρ r.h r.visits :=
  Orbit.circle (by have := h.ge;grind) h.pos _ _ h.price

theorem Long.clocks (h : r.Long) (m : t ∈ r.cells) :
    ∀ v ∈ r.adjust t, r.s ≤ v.2 ∧ v.2≤r.s+r.h := by
  intro v k
  obtain ⟨p,b,rfl⟩ := List.mem_map.mp k
  have u := mid_range (u:=t) (l:=r.mesh) h.pos m
  have q := Orbit.rotate_range h.orbit (Rat.le_of_lt u.1) u.2 b
  dsimp only;grind

theorem Long.line (h : r.Long) (t : Cell) : Orbit.lined r.b.d r.ρ (r.adjust t) := by
  rw [Orbit.lined,adjust,List.pairwise_map]
  apply (Orbit.rotate_lined h.orbit (mid t)).imp
  intro u v p
  simp only [Orbit.inOrder,Rat.mul_add] at p ⊢
  grind

theorem Long.whereAt (h : r.Long) {x} (p : r.central x=true) :
    (x,Orbit.moment r.visits x) ∈ r.visits :=
  Orbit.moment_mem (by rw [visits,Orbit.projection];exact h.route _ p)

theorem Long.actual (h : r.Long) (m : t ∈ r.cells) (p : r.central x=true)
    (u : r.b.live i=true)
    (k : r.delay i ≤ atPhase r.h (Orbit.moment r.visits x) t) :
    (r.caseOf t).usable i x=true := by
  let v := (x,atPhase r.h (Orbit.moment r.visits x) t+r.s)
  have e : v ∈ r.adjust t :=
    List.mem_map.mpr ⟨_,Orbit.rotate_mem.mpr ⟨_,h.whereAt p,rfl⟩,rfl⟩
  have n : 0≤v.2 := Rat.le_trans h.time (h.clocks m _ e).1
  have b : r.b.axis.left i≤v.2 := by unfold v;dsimp only;unfold delay at k;grind
  rw [Recovery.usable_iff]
  refine ⟨r.b.axis.place v.2,h.good.axis.full _,(h.good.axis.clock n).1,
    h.good.axis.last u b,?_⟩
  have eq : (r.caseOf t).project x=x := ite_eq_left p
  rw [eq]
  exact List.mem_append_right _ (Orbit.rides_show h.good.axis e n r.b.anchor)

end Roll
end Offline2087
