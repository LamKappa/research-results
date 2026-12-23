import Candidate.ShortLegs
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}
variable {o j : V} {K : Rat} {spec : Accuracy}

variable [DecidableEq V]

def shorten (X : List V) (z : Plan V) : Plan V := (z.1.map (shortLeg X),z.2)

theorem shrink_sig (X : List V) (w : Series V) :
    signature (w.map (shortLeg X))=signature w := by
  simp [signature,List.map_map,Function.comp_def,short_port]

theorem shrink_present (nd : X.Nodup) (h : Visits P X w) (m : Mark V) :
    m ∈ placements (w.map (shortLeg X)) ↔ m ∈ placements w := by
  constructor
  · intro e
    obtain ⟨p,a,b⟩ := List.mem_flatMap.mp e
    obtain ⟨v,t,rfl⟩ := List.mem_map.mp a
    have ⟨i,j⟩ := in_marks.mp b
    exact List.mem_flatMap.mpr ⟨v,t,in_marks.mpr ⟨i,
      (short_cover nd (fun _ z => h.point t z) _).mp j⟩⟩
  · intro e
    obtain ⟨v,t,g⟩ := List.mem_flatMap.mp e
    obtain ⟨i,j⟩ := in_marks.mp g
    exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨v,t,rfl⟩,in_marks.mpr ⟨i,
      (short_cover nd (fun _ z => h.point t z) _).mpr j⟩⟩

theorem Legal.short (h : Legal P X z) (nd : X.Nodup) : Legal P X (shorten X z) := by
  have q := shrink_present nd h.route
  refine ⟨⟨fun m e => h.route.stays m ((q m).mp e),?_,fun _ p t => (q _).mpr (h.route.must _ p t)⟩,
    ⟨h.choices.assigns,h.choices.choice,fun _ m b => (q _).mpr (h.choices.gated _ m b)⟩⟩
  intro v m;obtain ⟨a,t⟩ := h.route.full _ m
  exact ⟨a,(q _).mpr t⟩

theorem shrink_count (nd : X.Nodup) (h : Visits P X w) :
    (placements (w.map (shortLeg X))).length ≤ w.length*(X.length+1) := by
  have bound : ∀ v ∈ w, (marks (shortLeg X v)).length ≤ X.length+1 :=
    fun v m => short_size nd (fun _ z => h.point m z)
  clear h
  induction w with
  | nil => simp [placements]
  | cons v w ih =>
    have m := bound v (.head _)
    have t := ih (fun _ h => bound _ (.tail v h))
    rw [List.map_cons,marks_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem shrink_price (nd : X.Nodup) (d : Space V) (c : Color) (w : Series V) :
    toll d c (w.map (shortLeg X)) ≤ toll d c w := by
  induction w with
  | nil => exact Rat.le_refl
  | cons p w ih =>
    rw [List.map_cons,toll_cons,toll_cons]
    have := short_cost d nd c p;grind

theorem shrink_both (nd : X.Nodup) (d : Space V) (w : Series V) :
    work d (w.map (shortLeg X)) ≤ work d w := by
  rw [split_fare,split_fare]
  have := shrink_price nd d true w
  have := shrink_price nd d false w;grind

theorem simple_output (nd : X.Nodup) (z : Plan V) :
    ∀ v ∈ (shorten X z).1, simple X v := by
  intro v m;obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
  exact short_simple nd p

end OnlineRTSP.Route
