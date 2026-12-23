import Candidate.ActualOffer
namespace OnlineRTSP.Route
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {o : V} {X line a b : List V}
    {m : V → Rat} {rate C : Rat} {spec : Accuracy} {z : Plan V}


def omitted (X : List V) (o : V) (m : V → Rat) (a : List V) :=
  sumOn X (fun x => if x ∈ o::a then 0 else m x)

def firstCost (d : Space V) (X : List V) (o : V) (m : V → Rat) (rate : Rat) (a : List V) :=
  length d o a+rate*omitted X o m a

def firstRoad (z : Plan V) : List V :=
  match z.1 with
  | a::_ => a.2.2
  | [] => []

def firstMenu (d : Space V) (X : List V) (o : V) (m : V → Rat) (rate : Rat) (spec : Accuracy) :=
  (pairBook (bounty d X (fun _ => true) (fun x => rate*m x)) X o o spec).map firstRoad

def firstPass (d : Space V) (X : List V) (o : V) (m : V → Rat) (rate : Rat)
    (spec : Accuracy) (line : List V) :=
  cheapest (firstCost d X o m rate) (line++[o]) (firstMenu d X o m rate spec)

omit [DecidableEq V] in
theorem closed_pair (near : (o::line).Perm X) (endA : endpoint o a=o) (inside : a ⊆ X) :
    Routing X (fun _ => true) o o (joined o o a (line++[o])) := by
  have f := near.subset (List.mem_cons_self ..)
  have covers : X ⊆ o::(line++[o]) := fun _ m => List.mem_append_left [o] (near.symm.subset m)
  refine joined_legal f f inside ?_ endA (via_endpoint ..)
    (fun _ v => .inr (covers v)) (fun _ v _ => covers v)
  intro x v
  rcases List.mem_append.mp v with h|h
  · exact near.subset (.tail _ h)
  · exact (List.mem_singleton.mp h).symm ▸ f

omit [DecidableEq V] in
theorem closed_first (h : Routing X (fun _ => true) o o z.1) :
    endpoint o (firstRoad z)=o ∧ firstRoad z ⊆ X ∧
    toll d true z.1=length d o (firstRoad z) ∧
    ∃ v, z.1=joined o o (firstRoad z) v := by
  obtain ⟨u,v,e,p,_,k,_⟩ := h.extract
  have eq : firstRoad z=u := by rw [firstRoad,e];rfl
  rw [eq,e];exact ⟨p,k,(joined_prices ..).1,v,rfl⟩

theorem omitted_payment (X : List V) (o : V) (m : V → Rat) (a b : List V) (rate : Rat) :
    collected (fun x => rate*m x) X (joined o o a b) + rate*omitted X o m a =
      rate*sumOn X m := by
  rw [collected,omitted,←sum_left,←sumOn_add,←sum_left]
  apply sumOn_congr
  intro x _
  simp only [benefit,joined_head]
  split <;> grind

theorem first_valid (nd : X.Nodup) (near : (o::line).Perm X) :
    let route := firstPass d X o m rate spec line
    endpoint o route=o ∧ route ⊆ X ∧ firstCost d X o m rate route ≤ via d o o line := by
  let F := firstCost d X o m rate
  let L := firstMenu d X o m rate spec
  have ok := cheapest_le F (line++[o]) L (List.mem_cons_self ..)
  have full : F (line++[o])=via d o o line := by
    have zero : omitted X o m (line++[o])=0 := by
      unfold omitted
      conv => rhs;rw [← all_zero X]
      apply sumOn_congr;intro x k
      exact ite_eq_left (List.mem_append_left [o] (near.symm.subset k))
    unfold F firstCost
    rw [zero,Rat.mul_zero,Rat.add_zero];rfl
  rw [full] at ok
  change endpoint o (cheapest F _ L)=o ∧ cheapest F _ L ⊆ X ∧ _
  refine ⟨?_,?_,ok⟩
  · rcases List.mem_cons.mp (cheapest_mem F (line++[o]) L) with e|u
    · rw [e];exact via_endpoint ..
    obtain ⟨z,t,h⟩ := List.mem_map.mp u
    rw [←h];exact (closed_first (d:=d) (pair_live nd t).1.route).1
  · rcases List.mem_cons.mp (cheapest_mem F (line++[o]) L) with e|u
    · rw [e];intro x n
      rcases List.mem_append.mp n with h|h
      · exact near.subset (.tail _ h)
      · exact near.subset (List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))
    obtain ⟨z,t,h⟩ := List.mem_map.mp u
    rw [←h];exact (closed_first (d:=d) (pair_live nd t).1.route).2.1

end OnlineRTSP.Route
