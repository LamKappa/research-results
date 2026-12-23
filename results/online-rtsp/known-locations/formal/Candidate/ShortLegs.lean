import Candidate.SetupMachine
namespace OnlineRTSP.Route
open Network

variable {V : Type} [DecidableEq V] {p : Leg V} {X : List V} {w : Series V}

def interiorPoints (X : List V) (p : Leg V) := (X.erase (head p)).erase (last p)
def middle (X : List V) (p : Leg V) := recordFirst (interiorPoints X p) p.2.2
def shortLeg (X : List V) (p : Leg V) : Leg V :=
  (p.1,head p,middle X p++[last p])
def simple (_X : List V) (u : Leg V) :=
  ∃ t : List V, u.2.2=t++[last u] ∧ t.Nodup ∧ head u ∉ t ∧ last u ∉ t

theorem short_port (X : List V) (p : Leg V) : port (shortLeg X p)=port p := by
  simp only [port,shortLeg,head,last,via_endpoint]

theorem short_simple (nd : X.Nodup) (p : Leg V) : simple X (shortLeg X p) := by
  have t := first_record ((nd.erase (head p)).erase (last p)) p.2.2
  have h := port_eq.mp (short_port X p)
  refine ⟨middle X p,?_,t.2.1,?_,?_⟩
  · rw [h.2.2];rfl
  · rw [h.2.1]
    intro m
    have z := (t.2.2 _).mp m
    have y := nd.mem_erase_iff.mp (List.mem_of_mem_erase z.1)
    exact y.1 rfl
  · rw [h.2.2]
    intro m
    exact ((nd.erase (head p)).mem_erase_iff.mp ((t.2.2 _).mp m).1).1 rfl

theorem short_cover (nd : X.Nodup) (sub : nodes p ⊆ X) (x : V) :
    x ∈ nodes (shortLeg X p) ↔ x ∈ nodes p := by
  have t := first_record ((nd.erase (head p)).erase (last p)) p.2.2
  change x ∈ head p::(middle X p++[last p]) ↔ x ∈ head p::p.2.2
  constructor
  · intro m
    rcases List.mem_cons.mp m with q|u
    · exact List.mem_cons.mpr (.inl q)
    rcases List.mem_append.mp u with q|q
    · exact .tail _ (t.1.subset q)
    · obtain rfl := List.mem_singleton.mp q
      exact ends p
  · intro m
    have mem := sub m
    by_cases h : x=head p
    · exact List.mem_cons.mpr (.inl h)
    by_cases z : x=last p
    · exact .tail _ (List.mem_append_right _ (List.mem_singleton.mpr z))
    refine .tail _ (List.mem_append_left _ ((t.2.2 _).mpr ⟨?_,(List.mem_cons.mp m).resolve_left h⟩))
    exact (nd.erase (head p)).mem_erase_iff.mpr ⟨z,nd.mem_erase_iff.mpr ⟨h,mem⟩⟩

theorem short_size (nd : X.Nodup) (sub : nodes p ⊆ X) :
    (marks (shortLeg X p)).length ≤ X.length+1 := by
  have n := first_record ((nd.erase (head p)).erase (last p)) p.2.2
  have m := sub (starts p)
  have length := (List.perm_cons_erase m).length_eq
  have v : middle X p ⊆ X.erase (head p) :=
    fun _ x => List.mem_of_mem_erase ((n.2.2 _).mp x).1
  have := List.Nodup.length_le_of_subset n.2.1 v
  change (marks (shortLeg X p)).length ≤ _
  simp only [marks,shortLeg,nodes,List.length_map,List.length_cons,List.length_append,List.length_nil]
  rw [List.length_cons] at length
  unfold middle interiorPoints;omega

theorem short_cost (d : Space V) (nd : X.Nodup) (c : Color) (p : Leg V) :
    tollLeg d c (shortLeg X p) ≤ tollLeg d c p := by
  have old := first_record ((nd.erase (head p)).erase (last p)) p.2.2
  have value := via_subsequence d (head p) (last p) old.1
  rw [via_exact d (head p) (last p) p.2.2] at value
  rw [show endpoint (head p) p.2.2=last p by rfl,d.diag,Rat.add_zero] at value
  rw [leg_eq,leg_eq]
  by_cases a : p.1=c
  · rw [ite_eq_left (show (shortLeg X p).1=c from a),ite_eq_left a];exact value
  · rw [ite_eq_right (show (shortLeg X p).1≠c from a),ite_eq_right a];exact Rat.le_refl

end OnlineRTSP.Route
