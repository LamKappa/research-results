import Candidate.Offline2087.PreClock
import Candidate.Offline2087.Responsibility
namespace Offline2087.Pre
open OnlineRTSP OnlineRTSP.Network Offer Quota Channel

variable {C V : Type} [DecidableEq C] [DecidableEq V]
    {c : Axis C} {o : C → V} {ports : C → List V}
    {l : List (Orbit.VisitAt V)} {w : Walks V} {i : C} {x : V}

omit [DecidableEq V] in
theorem visibility (o : C → V) (l : List (Orbit.VisitAt V)) (w : Walks V) {j : Nat}
    (m : x ∈ Offer.Flow.tourList w j) :
    x ∈ vertices (ride c o l w (c.place (Offer.Flow.time j))) := by
  let y := c.place (Offer.Flow.time j)
  have t : x ∈ vertices (window c o w j y) := by
    change x ∈ vertices (Paint.loopAt y (o y) _ y)
    rw [Paint.loopAt,ite_eq_left rfl]
    exact Paint.inside _ _ (.tail _ m)
  have k : j=0 ∨ j=1 ∨ j=2 := by
    cases j with
    | zero => exact .inl rfl
    | succ j =>
      cases j with
      | zero => exact .inr (.inl rfl)
      | succ j =>
        cases j with
        | zero => exact .inr (.inr rfl)
        | succ j => change x ∈ ([] : List V) at m;contradiction
  apply vertices_monotone _ t
  intro e q
  simp only [ride,Paint.append,List.mem_append]
  rcases k with rfl|rfl|rfl
  · exact .inr (.inl (.inl q))
  · exact .inr (.inl (.inr q))
  · exact .inr (.inr q)

omit [DecidableEq V] in
theorem arc (h : c.Good) (o : C → V) (w : Walks V)
    {p : Orbit.VisitAt V} (m : p ∈ l) (v : (Circle.early p.2 || Circle.rear p.2)=true) :
    p.1 ∈ vertices (ride c o l w (c.place p.2)) := by
  have nn : 0≤p.2 := by
    have t := Tail.windows
    simp only [Circle.early,Circle.rear,Bool.or_eq_true,decide_eq_true_eq] at v;grind
  rw [Bool.or_eq_true] at v
  rcases v with a|a
  · have q : p ∈ front l := List.mem_filter.mpr ⟨m,a⟩
    exact vertices_monotone (fun _ u => List.mem_append_left _ (List.mem_append_left _ u))
      (Orbit.rides_show h q nn o)
  · have q : p ∈ rear l := List.mem_filter.mpr ⟨m,a⟩
    exact vertices_monotone (fun _ u => List.mem_append_left _ (List.mem_append_right _ u))
      (Orbit.rides_show h q nn o)

theorem feasible (h : c.Good) (base : ∀ i, c.live i=true → o i ∈ ports i) :
    Paint.Loops c ports (ride c o l w) := by
  have u (j : Nat) (k : j<3) : Paint.Loops c ports (window c o w j) := by
    have b := (h.clock (window_range k).1).1
    exact Paint.loopAt_ok b (base _ b) _
  exact ((Orbit.rides_ok base).extend (Orbit.rides_ok base)).extend
    (((u 0 (by decide)).extend (u 1 (by decide))).extend (u 2 (by decide)))

omit [DecidableEq V] in
theorem ends (h : c.Good) (late : Tail.a<c.left i) {v : V}
    (m : v ∈ vertices (ride c o l w i)) : c.live i=true ∧ v=o i := by
  have dis (j : Nat) (k : j<3) : window c o w j i=[] := by
    have b := window_range k
    have t := (h.clock b.1).2
    have p : c.place (Offer.Flow.time j)≠i := by
      intro q;rw [q] at t;have := Tail.windows;grind
    exact ite_eq_right p
  have blank {s : List (Orbit.VisitAt V)} (p : ∀ v ∈ s, 0≤v.2 ∧ v.2≤Tail.a) :
      Orbit.walk c s i=[] := by
    have e : Orbit.atColor c s i=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v m;obtain ⟨a,b⟩ := Orbit.on_arc.mp m
      obtain ⟨l,r⟩ := p v a
      have u := (h.clock l).2;rw [b] at u;grind
    rw [Orbit.walk,e,List.map_nil]
  have e : Orbit.walk c (front l) i=[] := blank (fun v m => by
    have := (front_in.mp m).2;have := Tail.windows;grind)
  have f : Orbit.walk c (rear l) i=[] := blank (fun v m => by
    have := (rear_in.mp m).2;have := Tail.windows;grind)
  simp only [ride,Paint.append,dis 0 (by decide),dis 1 (by decide),dis 2 (by decide),
    Orbit.rides,e,f] at m
  cases b : c.live i <;> simp [b,Paint.closed,moves,vertices,Quota.sources] at m
  exact ⟨rfl,m⟩

end Offline2087.Pre
