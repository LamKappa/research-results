import Candidate.OneGrid
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}

variable {o : V} {l : List V} {spec : Accuracy} {P : Rules V}

def straight (o : V) (l : List V) : Plan V :=
  ([(true,o,l++[o])],(o::l).map (fun v => (v,zeroTicket)))

theorem straight_legal (h : (o::l).Perm X) (d : Space V) :
    Legal (plain d X) X (straight o l) := by
  have point (x) (q : x ∈ X) : (true,x) ∈ placements (straight o l).1 :=
    List.mem_flatMap.mpr ⟨_,List.mem_cons_self ..,in_marks.mpr
      ⟨rfl,List.mem_append_left [o] (h.symm.subset q)⟩⟩
  refine ⟨⟨?_,fun x m => ⟨true,point x m⟩,?_⟩,⟨?_,?_,?_⟩⟩
  · intro x m
    obtain ⟨p,v,u⟩ := List.mem_flatMap.mp m
    obtain rfl := List.mem_singleton.mp v
    have z : x.2 ∈ (o::l)++[o] := (in_marks.mp u).2
    rcases List.mem_append.mp z with a|a
    · exact h.subset a
    · exact h.subset (List.mem_cons.mpr (.inl (List.mem_singleton.mp a)))
  · intro x _;simp [plain]
  · simpa [straight,Function.comp_def] using h
  · intro t m;obtain ⟨x,_,rfl⟩ := List.mem_map.mp m;exact .head _
  · intro t m;obtain ⟨x,_,rfl⟩ := List.mem_map.mp m;intro p;contradiction

theorem straight_spec (h : (o::l).Perm X) (d : Space V) :
    let p := straight o l
    signature p.1=[(true,o,o)] ∧
    work d p.1=via d o o l ∧ toll d true p.1=via d o o l ∧
    (roads p.1).length=X.length ∧ (placements p.1).length=X.length+1 ∧
    slots X p ≤ places X.length := by
  intro p
  have sig : signature p.1=[(true,o,o)] := by simp [p,straight,signature,port,head,last,via_endpoint]
  have t : toll d true p.1=via d o o l := by
    rw [show p.1=[(true,o,l++[o])] by rfl,toll_cons,leg_eq]
    change via d o o l+0=_;rw [Rat.add_zero]
  have other : toll d false p.1=0 := by
    rw [show p.1=[(true,o,l++[o])] by rfl,toll_cons,leg_eq]
    change (0:Rat)+0=0;grind
  have len := h.length_eq
  have charge : (roads p.1).length=X.length := by
    simp only [p,straight,roads,arcs,List.flatMap_singleton,List.length_map,moves_length,
      List.length_append,List.length_cons,List.length_nil];rw [List.length_cons] at len;omega
  have sz : (placements p.1).length=X.length+1 := by
    rw [count,charge];rfl
  exact ⟨sig,by rw [split_fare,t,other,Rat.add_zero],t,charge,sz,by rw [slots,sz,places];omega⟩

def halfAccuracy (K : Rat) (nn : 0 ≤ K) :=
  fixed K (Geo.tau/2) nn (by have := Geo.tau_pos;grind)

def singleBook [DecidableEq V] (d : Space V) (X : List V) (spec : Accuracy) :=
  book (plain d X) X spec 1 (places X.length) (resolution X.length)

def onePass (_o : V) (p : Plan V) :=
  match p.1 with
  | [] => []
  | t::_ => t.2.2

variable [DecidableEq V]

def singleChoices (d : Space V) (X : List V) (o : V) (spec : Accuracy) :=
  let rows := (singleBook d X spec).filter (fun x => decide (signature x.1=[(true,o,o)]))
  rows.map (fun z => recordFirst (X.erase o) (onePass o z))

theorem read_single {z : Plan V} (legal : Legal (plain d X) X z) (h : signature z.1=[(true,o,o)])
    (home : o ∈ X) (nd : X.Nodup) :
    let v := recordFirst (X.erase o) (onePass o z)
    (o::v).Perm X ∧ via d o o v ≤ toll d true z.1 := by
  rcases z with ⟨q,t⟩
  obtain ⟨p,rfl⟩ : ∃ p, q=[p] := by
    have g : q.length=1 := (portSize _).symm.trans (congrArg List.length h)
    exact List.length_eq_one_iff.mp g
  change [port p]=[(true,o,o)] at h
  have sig := List.singleton_inj.mp h
  obtain ⟨color,e0⟩ := Prod.mk.inj sig
  obtain ⟨first,last⟩ := Prod.mk.inj e0
  have cov : X.erase o ⊆ p.2.2 := by
    intro x m
    obtain ⟨a,j⟩ := legal.route.full x (List.mem_of_mem_erase m)
    obtain ⟨u,k,r⟩ := List.mem_flatMap.mp j
    have e : u=p := List.mem_singleton.mp k
    subst u
    exact (List.mem_cons.mp (in_marks.mp r).2).resolve_left (fun e => (nd.mem_erase_iff.mp m).1 (e.trans first))
  have goal : endpoint o p.2.2=o := by
    change head p=o at first
    exact (congrArg (fun x => endpoint x p.2.2) first.symm).trans last
  obtain ⟨perm,b⟩ := record_route d o o (nd.erase o) cov goal
  refine ⟨(perm.cons o).trans (List.perm_cons_erase home).symm,?_⟩
  have e : toll d true [p]=length d o p.2.2 := by
    rw [toll_cons,leg_eq,ite_eq_left color,first]
    exact Rat.add_zero _
  rw [show (show Plan V from ([p],t)).1=[p] by rfl,e]
  exact b

end OnlineRTSP.Route
