import Candidate.Offline2087.Scene
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment

/-! A projected event keeps the sample's discrete choices. Replayed
duration may be zero. Inactive components must already be saturated. -/
structure Move (V : Type) where
  burn : Side V → Bool
  paid : Option (Edge V)
  dt : Rat

namespace Move
variable {V : Type} (m : Move V) (s : State V)
def active := s.groups.filter m.burn
def off := s.groups.filter (fun C => !(m.burn C))
def rate (e : Edge V) := speed (m.active s) e
def piece : Segment V := ⟨m.active s,m.dt⟩
def groups :=
  match m.paid with
  | none => s.groups
  | some e => fuse s.groups e
def bought :=
  match m.paid with
  | none => s.bought
  | some e => e::s.bought
def apply : State V :=
  ⟨m.groups s,m.bought s,m.piece s::s.log,m.off s++s.asleep⟩

structure Legal (i : Instance V) : Prop where
  duration : 0 ≤ m.dt
  sleep : ∀ C ∈ m.off s, Saturated i.vs i.root i.p s.dual i.lam C
  room : ∀ C ∈ m.active s, C i.root=false → m.dt ≤ i.bank s C
  safe : ∀ e, m.dt*m.rate s e + Quota.load s.dual e ≤ i.c e
  edge : ∀ e, m.paid=some e → 0 < m.rate s e ∧
    m.dt * m.rate s e + Quota.load s.dual e=i.c e
  full : m.paid=none → 0<m.dt →
    ∃ C ∈ m.active s, C i.root=false ∧ m.dt=i.bank s C

theorem update (e : Edge V) :
    Quota.load (m.apply s).dual e = m.dt*m.rate s e + Quota.load s.dual e := load_step ..

variable {m s} {i : Instance V} {e : Edge V} {C : Side V}

theorem Legal.stepBudget (h : m.Legal s i) (a : i.Input) (t : i.Accurate s) :
    Budget i.vs i.root (m.apply s).dual i.p i.lam ∧
    laminar (m.apply s).dual s.groups ∧
    ∀ C ∈ s.groups, debt i.vs (m.apply s).dual C =
      (if (m.active s).any (fun U => inside i.vs U C) then m.dt else 0)+debt i.vs s.dual C := by
  apply extend_group a.full t.dual t.parts.parts t.compatible (m.active s)
    List.filter_sublist h.duration
  intro S k z;have p := h.room S k z
  unfold Instance.bank at p;grind

theorem Legal.opened (h : m.Legal s i) (k : m.paid=some e) : openEdge s.groups e :=
  speed_open (fun _ z => (List.mem_filter.mp z).1) (h.edge _ k).1

theorem Legal.old (h : m.Legal s i) (t : i.Accurate s) (p : e ∈ s.bought) :
    Quota.load (m.apply s).dual e=i.c e := by
  have k := h.duration
  have z : m.rate s e=0 :=
    stays (fun C k => t.parts.confined C k e p) (fun _ q => (List.mem_filter.mp q).1)
  rw [update,z,Rat.mul_zero,Rat.zero_add,t.tight e p]

theorem Legal.preserve (h : m.Legal s i) (a : i.Input) (t : i.Accurate s) :
    i.Accurate (m.apply s) := by
  obtain ⟨k,y,_⟩ := h.stepBudget a t
  refine ⟨?_,?_,k,fun e => by rw [update];exact h.safe e,?_,?_⟩
  · change Forest i.vs (m.groups s) (m.bought s)
    unfold groups bought
    cases q : m.paid with
    | none => exact t.parts
    | some e => exact t.parts.merge a.full (h.opened q)
  · change laminar (m.apply s).dual (m.groups s)
    unfold groups;split
    · exact y
    · next e z =>
      obtain ⟨X,Y,l,u⟩ := t.parts.parts.split (h.opened z)
      exact laminar_fused u y
  · intro e p
    change e ∈ m.bought s at p
    unfold bought at p;split at p
    · exact h.old t p
    · next f u =>
      rcases List.mem_cons.mp p with rfl|z
      · rw [update];exact (h.edge _ u).2
      · exact h.old t z
  · intro C p
    apply still_full h.duration (m.active s) k
    exact (List.mem_append.mp p).elim (h.sleep _) (t.closed _)

theorem Legal.awake (h : m.Legal s i) (member : C ∈ s.groups)
    (live : i.burning s C=true) : m.burn C=true := by
  by_cases p : m.burn C=true
  · exact p
  have u := h.sleep C (List.mem_filter.mpr ⟨member,by grind⟩)
  rw [Instance.burning,u.1,Instance.bank,u.2] at live;grind

theorem Legal.positive (h : m.Legal s i) (p : 0<m.dt) :
    m.active s=i.active s := by
  apply List.filter_congr
  intro C u
  apply Bool.eq_iff_iff.mpr
  refine ⟨?_,h.awake u⟩
  intro k
  by_cases r : C i.root=true
  · simp [Instance.burning,r]
  · have := h.room C (List.mem_filter.mpr ⟨u,k⟩) (by grind)
    unfold Instance.burning;grind

end Move
end Offline2087.Growth
