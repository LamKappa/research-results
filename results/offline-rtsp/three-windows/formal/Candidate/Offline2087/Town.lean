import Candidate.Offline2087.OrbitCode
import Candidate.Offline2087.PreAccess
namespace Offline2087
open OnlineRTSP OnlineRTSP.Network Offer Color Channel Quota

/-- Normalized data for a nonzero group, without the unknown comparison walks. -/
structure Town (C V : Type) where
  sys : Color.System C V
  d : Space V
  D : Rat
  marks : C → List V
  anchor : C → V
  first : V → C
  tree : Graph V

namespace Town
variable {C V : Type} [DecidableEq C] (b : Town C V)
def live (i : C) := !(b.marks i).isEmpty
def axis := b.sys.axis b.live
def price := sumOn b.tree (fare b.d)
def release (x : V) := b.sys.moment (b.first x)
def number (x : V) := b.sys.rank (b.first x)
def L (q : Color.Fraction C V) := b.sys.layers q b.number
def setup : Offer.Flow.WindowData V :=
  ⟨fun j => b.anchor (b.axis.place (Offer.Flow.time j)),b.tree,b.d,b.D⟩

structure Ready : Prop where
  schedule : b.sys.Schedule
  seed : b.live b.sys.seed=true
  origin : b.sys.moment b.sys.seed=0
  present : ∀ i, b.live i=true → b.anchor i ∈ b.marks i
  includes : ∀ i, b.marks i ⊆ b.sys.ports
  priority : ∀ x, b.live (b.first x)=true
  ontime : ∀ i x, b.sys.eligible i x=true → b.number x≤b.sys.rank i
  metric : b.sys.cost=fare b.d
  dia : Diameter b.d b.D
  bridge : Covers b.sys.ports [b.sys.root] b.tree
  attached : Quota.attached [b.sys.root] b.tree

variable {b}
theorem Ready.axis (h : b.Ready) : b.axis.Good := h.schedule.axis h.seed h.origin
theorem Ready.full (h : b.Ready) (x : V) : x ∈ b.sys.vs := h.schedule.data.vs_full x
theorem Ready.diameter (h : b.Ready) : 0≤b.D := by
  have k := h.dia b.sys.root b.sys.root
  rw [b.d.diag] at k;exact k

omit [DecidableEq C] in
theorem price_nonneg (b : Town C V) : 0≤b.price := nn_sum (fun _ _ => b.d.pos ..)

variable [DecidableEq V] {q : Color.Fraction C V}
theorem Ready.timed (h : b.Ready) (v : b.sys.Valid q) : (b.L q).Timed b.d :=
  h.schedule.timed v h.ontime h.metric

omit [DecidableEq V] in
theorem Ready.clocks (h : b.Ready) (q : Color.Fraction C V) (x : V) :
    Channel.Due (b.L q) x (b.release x) := by
  intro s m k
  obtain ⟨a,_,e⟩ := h.schedule.clock m
  change 4*b.sys.rank (b.first x) ≤ s.number at k
  exact Rat.le_trans (h.schedule.mono (c:=b.first x) (b:=b.sys.owner s) (by omega)) a

theorem Ready.windows (h : b.Ready) (q : Color.Fraction C V) :
    ((b.L q).flow b.d).Setup b.setup := by
  refine ⟨rfl,h.dia,h.bridge,?_⟩
  intro j k
  have t := (h.axis.clock (window_range k).1).1
  exact h.includes _ (h.present _ t)

variable (b q)
def extent := (b.L q).extent b.d
def ordinary := ((b.L q).dummy b.d).ordinary b.d
def scale := (b.L q).staticLength b.d/b.extent q
def visits := Orbit.list b.d (b.scale q) 0 b.sys.root (b.ordinary q)
def rotation := Orbit.dial (b.visits q)
def data := (b.L q).flow b.d
def report := runRow (b.L q) (b.data q) b.setup (b.rotation q)
def shifted := Orbit.rotate (b.extent q) (Circle.mid (b.report q).1.1) (b.visits q)
def pre := Pre.ride b.axis b.anchor (b.shifted q) (b.report q).2.1
def kept := (b.report q).2.2.1
def pairs := (b.report q).2.2.2
def residual := b.kept q ++ b.pairs q ++ (b.tree ++ b.tree)

variable {b q}
theorem Ready.ordinary (h : b.Ready) (v : b.sys.Valid q) :
    (b.sys.root::b.ordinary q).Perm b.sys.vs ∧
      b.extent q ≤ (b.L q).staticLength b.d ∧
      (b.L q).staticLength b.d ≤ b.extent q + 2*b.price := by
  have t := (h.timed v).static h.bridge
  exact ⟨t.1,t.2.2.2.2⟩

theorem Ready.factor (h : b.Ready) (v : b.sys.Valid q) (p : 0 < b.extent q) :
    1≤b.scale q ∧ b.scale q*b.extent q=(b.L q).staticLength b.d ∧
      b.scale q*b.extent q ≤ b.extent q+2*b.price := by
  have t : b.scale q*b.extent q=(b.L q).staticLength b.d :=
    Rat.div_mul_cancel (Rat.ne_of_gt p)
  have u := (h.ordinary v).2
  exact ⟨Rat.le_of_mul_le_mul_right (by rw [t,Rat.one_mul];exact u.1) p,t,
    by rw [t];exact u.2⟩

theorem Ready.circle (h : b.Ready) (v : b.sys.Valid q) (p : 0 < b.extent q) :
    Orbit.CirclePath b.d (b.scale q) (b.extent q) (b.visits q) :=
  Orbit.circle (by have := (h.factor v p).1;grind) p _ _ (h.factor v p).2.1

theorem Ready.all (h : b.Ready) (v : b.sys.Valid q) (x : V) :
    x ∈ (b.visits q).map Prod.fst := by
  rw [visits,Orbit.projection]
  exact (h.ordinary v).1.mem_iff.mpr (h.full x)
end Town
end Offline2087
