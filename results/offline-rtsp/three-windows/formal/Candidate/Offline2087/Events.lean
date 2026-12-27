import Candidate.Offline2087.Rates
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment

/-! Concrete growth at a fixed rational parameter. Only available edges
and awakenings with a finite non-root budget participate. The chosen
event stores the step duration and, on a purchase, the physical edge. -/
structure Instance (V : Type) where
  vs : List V
  root : V
  p : V → Rat
  c : Edge V → Rat
  lam : Rat

structure State (V : Type) where
  groups : Parts V
  bought : Graph V
  log : List (Segment V)
  asleep : Parts V

variable {V : Type}
def empty [DecidableEq V] (vs : List V) : State V := ⟨singles vs,[],[],[]⟩
def State.dual (s : State V) := history s.log
def State.read (s : State V) : Trial V := ⟨s.bought,s.asleep⟩

namespace Instance
variable (i : Instance V) (s : State V)
def bank (C : Side V) := i.lam*region i.vs i.p C-debt i.vs s.dual C
def burning (C : Side V) := C i.root || decide (0<i.bank s C)
def active := s.groups.filter (i.burning s)
def inactive := s.groups.filter (fun C => !(i.burning s C))
def rate (e : Edge V) := speed (i.active s) e
def delay (e : Edge V) := (i.c e-Quota.load s.dual e)/i.rate s e

abbrev Event (V : Type) := Option (Edge V) × Rat
def links := ((complete i.vs).filter (fun e => decide (0<i.rate s e))).map
    (fun e => (some e,i.delay s e))
def stops : List (Event V) :=
  ((i.active s).filter (fun C => !(C i.root))).map fun C => (none,i.bank s C)
def events : List (Event V) := i.links s ++ i.stops s
def choose : List (Event V) → Event V
  | [] => (none,0)
  | a::l => cheapest Prod.snd a l
def winner := choose (i.events s)
def dt := (i.winner s).2
def piece : Segment V := ⟨i.active s,i.dt s⟩
def step : State V :=
  let z := i.piece s::s.log
  let d := i.inactive s ++ s.asleep
  match (i.winner s).1 with
  | none => ⟨s.groups,s.bought,z,d⟩
  | some e => ⟨fuse s.groups e,e::s.bought,z,d⟩

structure Input : Prop where
  full : ∀ v, v ∈ i.vs
  unique : i.vs.Nodup
  fees : ∀ e, 0 ≤ i.c e
  gains : ∀ v, 0 ≤ i.p v
  nn : 0 ≤ i.lam

structure Accurate : Prop where
  parts : Forest i.vs s.groups s.bought
  compatible : laminar s.dual s.groups
  dual : Budget i.vs i.root s.dual i.p i.lam
  budget : ∀ e, Quota.load s.dual e ≤ i.c e
  tight : ∀ e ∈ s.bought, Quota.load s.dual e=i.c e
  closed : ∀ C ∈ s.asleep, Saturated i.vs i.root i.p s.dual i.lam C

variable {i s} {e : Edge V} {C : Side V}

theorem links_iff (i : Instance V) (s : State V) (u : Event V) :
    u ∈ i.links s ↔ ∃ e ∈ complete i.vs, 0<i.rate s e ∧ u=(some e,i.delay s e) := by
  simp only [links,List.mem_map,List.mem_filter,decide_eq_true_eq]
  grind
theorem stops_iff (i : Instance V) (s : State V) (u : Event V) :
    u ∈ i.stops s ↔ ∃ C ∈ i.active s, C i.root=false ∧ u=(none,i.bank s C) := by
  simp only [stops,List.mem_map,List.mem_filter]
  grind
theorem selected (i : Instance V) (s : State V) :
    (i.winner s ∈ i.events s ∧ ∀ u ∈ i.events s, i.dt s ≤ u.2) ∨
      (i.events s=[] ∧ i.winner s=(none,0)) := by
  unfold dt winner
  cases i.events s with
  | nil => exact .inr ⟨rfl,rfl⟩
  | cons a l => exact .inl ⟨cheapest_mem ..,fun u m => cheapest_le _ _ _ m⟩

theorem winner_event (i : Instance V) (s : State V) :
    (∃ e, 0 < i.rate s e ∧ (i.winner s).1=some e ∧ i.dt s=i.delay s e) ∨
    ((i.winner s).1=none ∧
      ((i.events s=[] ∧ i.dt s=0) ∨
       ∃ C ∈ i.active s, C i.root=false ∧ i.dt s=i.bank s C)) := by
  rcases selected i s with ⟨m,_⟩|⟨z,k⟩
  · rcases List.mem_append.mp m with u|u
    · obtain ⟨e,_,p,t⟩ := (links_iff ..).mp u
      exact .inl ⟨e,p,congrArg Prod.fst t,congrArg Prod.snd t⟩
    · obtain ⟨a,p,q,t⟩ := (stops_iff ..).mp u
      exact .inr ⟨congrArg Prod.fst t,.inr ⟨a,p,q,congrArg Prod.snd t⟩⟩
  · exact .inr ⟨congrArg Prod.fst k,.inl ⟨z,congrArg Prod.snd k⟩⟩

theorem next_le {u : Event V} (m : u ∈ i.events s) : i.dt s ≤ u.2 := by
  rcases selected i s with ⟨_,p⟩|⟨z,_⟩
  · exact p _ m
  · rw [z] at m;contradiction

theorem active_nonroot (m : C ∈ i.active s) (k : C i.root=false) : 0 < i.bank s C := by
  have t := (List.mem_filter.mp m).2
  unfold burning at t;grind

theorem next_sleep (m : C ∈ i.active s) (k : C i.root=false) :
    i.dt s ≤ i.bank s C :=
  next_le (u:=(none,i.bank s C)) (List.mem_append_right _
    ((stops_iff ..).mpr ⟨C,m,k,rfl⟩))

theorem next_edge (h : i.Input) (p : 0 < i.rate s e) :
    i.dt s ≤ i.delay s e :=
  next_le (u:=(some e,i.delay s e)) (List.mem_append_left _
    ((links_iff ..).mpr ⟨e,in_complete.mpr ⟨h.full _,h.full _⟩,p,rfl⟩))

theorem duration (h : i.Accurate s) : 0 ≤ i.dt s := by
  rcases winner_event i s with ⟨e,p,_,v⟩|⟨_,⟨_,v⟩|⟨C,m,k,v⟩⟩
  · apply Rat.le_of_mul_le_mul_right _ p
    rw [v,delay,Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt p)]
    have := h.budget e;grind
  · rw [v];exact Rat.le_refl
  · rw [v];exact Rat.le_of_lt (active_nonroot m k)

end Instance
end Offline2087.Growth
