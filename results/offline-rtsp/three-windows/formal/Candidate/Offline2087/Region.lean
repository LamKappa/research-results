import Candidate.Offline2087.Catalogue
import Candidate.Offline2087.Project
import Candidate.Offline2087.Flatten
import Candidate.Offline2087.TownCall

namespace Offline2087.Blocks
structure Region (C V : Type) where
  f : Field C V
  area : Quota.Side V
  p : Post C V
  pin : C × V
end Offline2087.Blocks

namespace Offline2087.Blocks.Region
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq C] [DecidableEq V] (b : Region C V)
def center := b.pin.2
def points := land b.f b.area
def far := cheapest (fun x => -b.f.d.d b.center x) b.center b.points
def portals := b.p.map Prod.snd
def terms := b.f.vs.filter (fun x => decide (x∈b.far::b.portals))
def geometry : Ground V := ⟨b.f.d,b.points,b.terms,b.center⟩
def spine := b.geometry.tree
def P := sumOn b.spine (fare b.f.d)
def D := 2*b.f.d.d b.center b.far
def shadows := b.f.vs.filter fun x => !(b.area x)
def project (x : V) := if b.area x then x else b.center
def marks (i : C) := pins b.p i ++ (if b.pin.1=i then b.shadows else [])
def ports := b.portals++b.shadows
def live (i : C) := !(b.marks i).isEmpty
def anchor (i : C) := (b.marks i).headD b.center
def tree := b.spine++Comparison.star b.center b.shadows
def metric := pullMetric b.f.d b.project 1 (by decide)
def choose (l : List C) := cheapest (fun i => (rank b.f i:Rat)) (l.headD b.pin.1) l
def origin := b.choose (b.f.labels.filter b.live)
def possible (x : V) (i : C) := b.live i && decide (rank b.f (b.f.due x)≤rank b.f i)
def first (x : V) := if b.area x then b.choose (b.f.labels.filter (b.possible x)) else b.pin.1

structure Setup : Prop where
  regular : Regular b.f
  included : ∀ t∈b.p, b.area t.2=true
  valid : b.pin∈b.p

variable {b}
omit [DecidableEq C] [DecidableEq V] in
theorem Setup.home (h : b.Setup) : b.area b.center=true := h.included _ h.valid

omit [DecidableEq C] [DecidableEq V] in
theorem through_pin {x : V} (v : x∈b.portals) :
    ∃ i, (i,x)∈b.p := by
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp v
  exact ⟨_,m⟩

omit [DecidableEq V] in
theorem real_port {x : V} {i : C} (v : x∈pins b.p i) : x∈b.portals :=
  List.mem_map.mpr ⟨_,has_pin.mp v,rfl⟩

omit [DecidableEq C] [DecidableEq V] in
theorem Setup.in_region (h : b.Setup) {x : V} (v : x∈b.portals) : b.area x=true := by
  obtain ⟨i,m⟩ := through_pin v
  exact h.included _ m
omit [DecidableEq C] [DecidableEq V] in
theorem Setup.portal (h : b.Setup) : b.center ∈ b.portals := List.mem_map.mpr ⟨_,h.valid,rfl⟩
omit [DecidableEq C] [DecidableEq V] in
theorem Setup.remote (h : b.Setup) : b.area b.far=true := by
  have m : b.far ∈ b.center::b.points := cheapest_mem ..
  rcases List.mem_cons.mp m with e|k
  · rw [e];exact h.home
  · exact (in_land h.regular).mp k

omit [DecidableEq C] in
theorem Setup.mem (h : b.Setup) {x : V} : x ∈ b.terms ↔ x=b.far ∨ x∈b.portals := by
  simp only [terms,List.mem_filter,decide_eq_true_eq,List.mem_cons,h.regular.pts,true_and]

omit [DecidableEq C] in
theorem Setup.terms (h : b.Setup) {x : V} (k : x∈b.terms) : b.area x=true := by
  rcases h.mem.mp k with e|m
  · rw [e];exact h.remote
  · exact h.in_region m

omit [DecidableEq C] in
theorem Setup.geometry (h : b.Setup) : b.geometry.Sound := by
  exact ⟨fun _ k => (in_land h.regular).mpr (h.terms k),h.mem.mpr (.inr h.portal),
    h.regular.nd.filter _,h.regular.nd.filter _⟩

omit [DecidableEq C] in
theorem Setup.survey (h : b.Setup) {K : Nat} (n : b.p.length≤K) :
    Survey b.f b.area K b.geometry := by
  have a : b.terms⊆b.far::b.portals := fun _ m => List.mem_cons.mpr (h.mem.mp m)
  refine ⟨rfl,rfl,h.geometry,Nat.le_trans (Comparison.totals h.geometry.clean a) ?_⟩
  rw [List.length_cons,portals,List.length_map];omega

omit [DecidableEq C] [DecidableEq V] in
theorem Setup.in_place (h : b.Setup) (x : V) : b.area (b.project x)=true := by
  unfold project;split
  · assumption
  · exact h.home

omit [DecidableEq C] [DecidableEq V] in
theorem Setup.diameter (h : b.Setup) (x y : V) : b.metric.d x y≤b.D := by
  have k (x : V) : b.f.d.d b.center (b.project x) ≤ b.f.d.d b.center b.far := by
    have t : b.project x ∈ b.points := (in_land h.regular).mpr (h.in_place x)
    have a : -b.f.d.d b.center b.far ≤ -b.f.d.d b.center (b.project x) :=
      cheapest_le (fun v => -b.f.d.d b.center v) b.center b.points (.tail _ t)
    grind
  have t := b.f.d.tri (b.project x) b.center (b.project y)
  rw [b.f.d.symm _ b.center] at t
  have := k x; have := k y
  change b.f.d.d (b.project x) (b.project y)*1 ≤ _
  unfold D;grind
end Offline2087.Blocks.Region
