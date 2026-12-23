import Candidate.LateClock
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}


structure Junction (f : V → V) (X : List V) (o : V)
    (p : List (V × Rat)) (time : Rat) (a : V) (front back : List V) : Prop where
  visit : f a ∈ X
  join : roadList o p=front++back
  first : endpoint o front=a
  last : endpoint a back=o
  early : o::(prefixAt p time).map Prod.fst ⊆ o::front
  late : ∀ v ∈ (suffixAt p time).map Prod.fst, f v ∈ X → v ∈ a::back
  after : (moves a back).Sublist (lateEdges o p time)

omit [DecidableEq V] in
theorem first_true (f : V → V) (X : List V) {l : List V}
    (hit : ∃ v ∈ l, f v ∈ X) :
    ∃ a L R, l=L++a::R ∧ f a ∈ X ∧ ∀ v ∈ L, f v ∉ X := by
  classical
  induction l with
  | nil => simp at hit
  | cons x l ih =>
    by_cases ok : f x ∈ X
    · exact ⟨x,[],l,rfl,ok,by simp⟩
    · obtain ⟨v,m,u⟩ := hit
      have t := (List.mem_cons.mp m).resolve_left (by intro eq;subst v;contradiction)
      obtain ⟨a,L,R,r,p,s⟩ := ih ⟨_,t,u⟩
      refine ⟨a,x::L,R,by rw [r,List.cons_append],p,?_⟩
      intro y m;rcases List.mem_cons.mp m with rfl|j
      · exact ok
      · exact s _ j

omit [DecidableEq V] in
theorem behind (x : V) (l : List V) (a : V) (u R : List V)
    (e : x::l=u++a::R) : (moves a R).Sublist (moves x l) := by
  induction u generalizing x l with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e;exact List.Sublist.refl _
  | cons b u ih =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    change (moves a R).Sublist (moves x (u++a::R))
    cases h : u++a::R with
    | nil => simp at h
    | cons w v => exact .cons _ (ih w v h.symm)

omit [DecidableEq V] in
theorem junction (f : V → V) (home : f o ∈ X) (p : List (V × Rat)) (time : Rat) :
    ∃ a L R, Junction f X o p time a L R := by
  let pre := (prefixAt p time).map Prod.fst
  let post := (suffixAt p time).map Prod.fst
  have viewed : ∃ v ∈ post++[o], f v ∈ X := ⟨_,List.mem_append_right _ (.head _),home⟩
  obtain ⟨a,l,r,h,hit,no⟩ := first_true f X viewed
  let left := pre++l++[a]
  have eq : roadList o p=left++r := by
    rw [roadList]
    conv => lhs;rw [←time_cut p time,List.map_append,List.append_assoc]
    change pre++(post++[o])=_
    rw [h];simp [left]
  have first : endpoint o left=a := Route.via_endpoint ..
  have finish : endpoint o (roadList o p)=o := Route.via_endpoint ..
  refine ⟨a,left,r,hit,eq,first,?_,?_,?_,?_⟩
  · rw [eq,endpoint_join,first] at finish;exact finish
  · intro v m
    exact List.mem_append_left [a] (List.mem_append_left l m)
  · intro v m inside
    have t : v ∈ post++[o] := List.mem_append_left _ m
    rw [h] at t
    exact (List.mem_append.mp t).resolve_left (fun z => no _ z inside)
  · unfold post at h
    cases t : suffixAt p time with
    | nil =>
      rw [t,List.map_nil,List.nil_append] at h
      have e := congrArg List.length h
      rw [List.length_append,List.length_cons,List.length_nil,List.length_cons] at e
      have g := List.eq_nil_of_length_eq_zero (by omega : r.length=0)
      rw [g,moves];exact List.nil_sublist _
    | cons v w =>
      rw [t,List.map_cons,List.cons_append] at h
      rw [lateEdges,t]
      exact behind v.1 (roadList o w) a l r h

omit [DecidableEq V] in
theorem Junction.arcs {f : V → V} {L R : List V}
    (v : Junction f X o p time x L R) :
    moves o (roadList o p)=moves o L++moves x R := by
  rw [v.join,moves_join,v.first]

end OnlineRTSP.Geo
