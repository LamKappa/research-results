import Candidate.SuffixOrder

namespace OnlineRTSP.Route
open Network
abbrev Color := Bool
abbrev Mark (V : Type) := Color × V
abbrev Arc (V : Type) := Color × Edge V
abbrev Leg (V : Type) := Color × V × List V
abbrev Series (V : Type) := List (Leg V)
abbrev Port (V : Type) := Color × V × V

variable {V : Type}

def nodes (p : Leg V) := p.2.1::p.2.2
def head (p : Leg V) := p.2.1
def last (p : Leg V) := endpoint p.2.1 p.2.2
def marks (p : Leg V) : List (Mark V) := (nodes p).map (Prod.mk p.1)
def arcs (p : Leg V) : List (Arc V) := (moves p.2.1 p.2.2).map (Prod.mk p.1)
def port (p : Leg V) : Port V := (p.1,head p,last p)
def placements (s : Series V) := s.flatMap marks
def roads (s : Series V) := s.flatMap arcs
def signature (s : Series V) := s.map port
def seam (p q : Leg V) : Arc V := (p.1,last p,head q)
def glue (p q : Leg V) : Leg V := (p.1,head p,p.2.2++nodes q)

theorem length_marks (p : Leg V) : (marks p).length = (arcs p).length+1 := by
  rw [marks,nodes,List.length_map,List.length_cons,arcs,List.length_map,moves_length]

theorem count (s : Series V) : (placements s).length=(roads s).length+s.length := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    change (marks p++placements s).length = (arcs p++roads s).length+(s.length+1)
    rw [List.length_append,List.length_append,ih,length_marks];omega

theorem in_marks {p : Leg V} {m : Mark V} : m ∈ marks p ↔ m.1=p.1 ∧ m.2 ∈ nodes p := by
  rcases m with ⟨c,x⟩;simp [marks];grind

theorem starts (p : Leg V) : head p ∈ nodes p := .head _

theorem ends (p : Leg V) : last p ∈ nodes p := by
  suffices h : ∀ x : V, ∀ l : List V, endpoint x l ∈ x::l from h _ _
  intro x l
  induction l generalizing x with
  | nil => exact .head _
  | cons a l ih => exact .tail _ (ih a)

theorem starts_at {p : Leg V} {l : Series V} (m : p ∈ l) : (p.1,head p) ∈ placements l :=
  List.mem_flatMap.mpr ⟨_,m,in_marks.mpr ⟨rfl,starts _⟩⟩

theorem ends_at {p : Leg V} {l : Series V} (m : p ∈ l) : (p.1,last p) ∈ placements l :=
  List.mem_flatMap.mpr ⟨_,m,in_marks.mpr ⟨rfl,ends _⟩⟩

theorem glued (p q : Leg V) : port (glue p q)=(p.1,head p,last q) := by
  simp only [port,head,last,glue,nodes,endpoint_join,endpoint]

theorem glue_marks {p q : Leg V} (matchColor : p.1=q.1) :
    marks (glue p q) = marks p++marks q := by
  simp only [marks,nodes,glue,head,List.map_cons,List.map_append,List.cons_append,matchColor]

theorem glue_arcs {p q : Leg V} (matchColor : p.1=q.1) :
    arcs (glue p q) = arcs p++seam p q::arcs q := by
  simp only [arcs,glue,nodes,head,moves_join,moves,List.map_cons,List.map_append,seam,last,matchColor]

theorem port_eq {p q : Leg V} : port p=port q ↔ p.1=q.1 ∧ head p=head q ∧ last p=last q := by
  simp [port]

theorem portSize (s : Series V) : (signature s).length=s.length := List.length_map _

theorem labeled_arc {p : Leg V} {a : Arc V} (m : a ∈ arcs p) :
    a.1=p.1 ∧ a.2.1 ∈ nodes p ∧ a.2.2 ∈ nodes p := by
  have loc : Local (nodes p) (moves p.2.1 p.2.2) :=
    moves_local (.head _) (fun _ m => .tail _ m)
  obtain ⟨e,t,eq⟩ := List.mem_map.mp m
  subst a;exact ⟨rfl,loc e t⟩

theorem arc_marks {s : Series V} {a : Arc V} (m : a ∈ roads s) :
    (a.1,a.2.1) ∈ placements s ∧ (a.1,a.2.2) ∈ placements s := by
  obtain ⟨p,h,k⟩ := List.mem_flatMap.mp m
  obtain ⟨u,r,t⟩ := labeled_arc k
  exact ⟨List.mem_flatMap.mpr ⟨p,h,in_marks.mpr ⟨u,r⟩⟩,
    List.mem_flatMap.mpr ⟨p,h,in_marks.mpr ⟨u,t⟩⟩⟩

end OnlineRTSP.Route
