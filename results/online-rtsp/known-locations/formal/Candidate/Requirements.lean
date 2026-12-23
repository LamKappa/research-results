import Candidate.ProjectionRuns
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}


/-- A choice carries its two grid indices, its reward and two exact costs. -/
abbrev Ticket := Bool × Nat × Nat × Rat × Rat × Rat
abbrev Record (V : Type) := V × Ticket
abbrev Bundle (V : Type) := List (Record V)
abbrev Plan (V : Type) := Series V × Bundle V

def need (p : Record V) := p.2.1
def first (p : Record V) := p.2.2.1
def second (p : Record V) := p.2.2.2.1
def gain (p : Record V) := p.2.2.2.2.1
def exactData (p : Record V) := p.2.2.2.2.2

structure Rules (V : Type) where
  space : Space V
  grid : Rat
  required : V → Bool
  menu : V → List Ticket

def expense (r : Bundle V) := totalBits first r
def reserve (r : Bundle V) := totalBits second r
def reward (r : Bundle V) := sumOn r gain

variable {P : Rules V} {r r' f f' : Bundle V}

structure Visits (P : Rules V) (X : List V) (w : Series V) : Prop where
  stays : ∀ m ∈ placements w, m.2 ∈ X
  full : ∀ x ∈ X, ∃ tag, (tag,x) ∈ placements w
  must : ∀ x ∈ X, P.required x=true → (false,x) ∈ placements w

structure Grants (P : Rules V) (X : List V) (w : Series V) (r : Bundle V) : Prop where
  assigns : (r.map Prod.fst).Perm X
  choice : ∀ t ∈ r, t.2 ∈ P.menu t.1
  gated : ∀ t ∈ r, need t=true → (true,t.1) ∈ placements w

structure Legal (P : Rules V) (X : List V) (z : Plan V) : Prop where
  route : Visits P X z.1
  choices : Grants P X z.1 z.2

theorem Visits.point (h : Visits P X w) {p : Leg V} (m : p ∈ w) {x : V}
    (xmem : x ∈ nodes p) : x ∈ X :=
  h.stays (p.1,x) (List.mem_flatMap.mpr ⟨p,m,in_marks.mpr ⟨rfl,xmem⟩⟩)

theorem Visits.roads (h : Visits P X w) {v} (m : v ∈ Route.roads w) :
    v.2.1 ∈ X ∧ v.2.2 ∈ X :=
  ⟨h.stays _ (arc_marks m).1,h.stays _ (arc_marks m).2⟩

theorem Visits.nonempty (h : Visits P X w) {x} (m : x ∈ X) : 0<w.length := by
  obtain ⟨t,q⟩ := h.full x m
  cases w
  · contradiction
  · simp

theorem Visits.restrict (h : Visits P X w) (proj : Restricts c w u) :
    Visits P (X.filter c) u := by
  constructor
  · intro x p
    have z := List.mem_filter.mp (proj.pos.symm.subset p)
    exact List.mem_filter.mpr ⟨h.stays x z.1,z.2⟩
  · intro x p
    obtain ⟨m,l⟩ := List.mem_filter.mp p
    obtain ⟨t,q⟩ := h.full x m
    exact ⟨t,proj.pos.subset (List.mem_filter.mpr ⟨q,l⟩)⟩
  · intro x p req
    obtain ⟨m,l⟩ := List.mem_filter.mp p
    exact proj.pos.subset (List.mem_filter.mpr ⟨h.must x m req,l⟩)

def restrictLabels (c : V → Bool) (r : Bundle V) := r.filter (fun t => c t.1)

theorem Grants.restrict (h : Grants P X w r) (proj : Restricts c w u) :
    Grants P (X.filter c) u (restrictLabels c r) := by
  constructor
  · have t := h.assigns.filter c
    rw [List.filter_map] at t;exact t
  · intro x m;exact h.choice x (List.mem_filter.mp m).1
  · intro x m p
    obtain ⟨old,inside⟩ := List.mem_filter.mp m
    exact proj.pos.subset (List.mem_filter.mpr ⟨h.gated x old p,inside⟩)

theorem Legal.restrict (h : Legal P X (w,r)) (proj : Restricts c w u) :
    Legal P (X.filter c) (u,restrictLabels c r) :=
  ⟨h.route.restrict proj,h.choices.restrict proj⟩

theorem Visits.join (left : Visits P X u) (right : Visits P Y v) (same : (X++Y).Perm Z)
    (p : Weave u v w e) : Visits P Z w := by
  constructor
  · intro x m
    apply same.subset
    rcases List.mem_append.mp (p.items.subset m) with a|a
    · exact List.mem_append_left _ (left.stays x a)
    · exact List.mem_append_right _ (right.stays x a)
  · intro x m
    rcases List.mem_append.mp (same.symm.subset m) with a|a
    · obtain ⟨c,g⟩ := left.full _ a
      exact ⟨c,p.items.symm.subset (List.mem_append_left _ g)⟩
    · obtain ⟨c,g⟩ := right.full _ a
      exact ⟨c,p.items.symm.subset (List.mem_append_right _ g)⟩
  · intro x m req
    apply p.items.symm.subset
    rcases List.mem_append.mp (same.symm.subset m) with a|a
    · exact List.mem_append_left _ (left.must x a req)
    · exact List.mem_append_right _ (right.must x a req)

theorem Grants.join (left : Grants P X u r) (right : Grants P Y v f) (same : (X++Y).Perm Z)
    (p : Weave u v w e) : Grants P Z w (r++f) := by
  constructor
  · rw [List.map_append];exact (left.assigns.append right.assigns).trans same
  · intro t m
    rcases List.mem_append.mp m with a|a
    · exact left.choice t a
    · exact right.choice t a
  · intro t m h
    apply p.items.symm.subset
    rcases List.mem_append.mp m with a|a
    · exact List.mem_append_left _ (left.gated t a h)
    · exact List.mem_append_right _ (right.gated t a h)

theorem Legal.join (left : Legal P X (u,r)) (right : Legal P Y (v,f))
    (same : (X++Y).Perm Z) (p : Weave u v w e) : Legal P Z (w,r++f) :=
  ⟨left.route.join right.route same p,left.choices.join right.choices same p⟩

end OnlineRTSP.Route
