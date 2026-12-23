import Candidate.PlanTable
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}

variable {x : V} {M : Nat}

def costs (p : Bundle V) := (expense p,reserve p)
def quoteKeys (k M : Nat) := Geo.cart (bins (k*M)) (bins (k*M))

theorem split_grants (g : Grants P (x::X) w r) :
    ∃ t u, t ∈ P.menu x ∧ (t.1=true → (true,x) ∈ placements w) ∧
      r.Perm ((x,t)::u) ∧ Grants P X w u := by
  have mem : x ∈ r.map Prod.fst := g.assigns.symm.subset (.head _)
  obtain ⟨⟨y,t⟩,m,eq⟩ := List.mem_map.mp mem
  change y=x at eq;subst y
  obtain ⟨u,v,k⟩ := List.mem_iff_append.mp m
  have s : r.Perm ((x,t)::(u++v)) := k ▸ List.perm_middle
  have h := ((s.map Prod.fst).symm.trans g.assigns)
  refine ⟨t,u++v,g.choice _ m,g.gated _ m,s,h.cons_inv,?_,?_⟩
  · exact fun _ p => g.choice _ (s.symm.subset (.tail _ p))
  · exact fun _ p => g.gated _ (s.symm.subset (.tail _ p))

theorem increase_grants (g : Grants P X w r) {t : Ticket} (m : t ∈ P.menu x)
    (p : t.1=true → (true,x) ∈ placements w) :
    Grants P (x::X) w ((x,t)::r) := by
  refine ⟨g.assigns.cons x,?_,?_⟩
  · intro u a
    rcases List.mem_cons.mp a with rfl|a
    · exact m
    · exact g.choice _ a
  · intro u a
    rcases List.mem_cons.mp a with rfl|a
    · exact p
    · exact g.gated _ a

variable [DecidableEq V]
def openAt (w : Series V) (x : V) (q : Ticket) :=
  !q.1 || decide ((true,x) ∈ placements w)

def issue (P : Rules V) (w : Series V) (x : V) (t : List (Bundle V)) :=
  ((P.menu x).filter (openAt w x)).flatMap (fun q => t.map (List.cons (x,q)))

def quotes (P : Rules V) (w : Series V) (M : Nat) : List V → List (Bundle V)
  | [] => [[]]
  | x::l => shelf (quoteKeys (l.length+1) M) costs (fun r => -reward r)
    (issue P w x (quotes P w M l))

theorem open_iff {t : Ticket} : openAt w x t=true ↔ (t.1=true → (true,x) ∈ placements w) := by
  cases e : t.1 <;> simp [openAt,e]

theorem issued (P : Rules V) (w : Series V) (M : Nat) (X : List V) :
    ∀ r ∈ quotes P w M X, Grants P X w r := by
  induction X with
  | nil =>
    intro r m;obtain rfl := List.mem_singleton.mp m
    exact ⟨.nil,by simp,by simp⟩
  | cons x l ih =>
    intro r m
    rw [quotes] at m
    obtain ⟨q,u,t⟩ := List.mem_flatMap.mp (shelf_entry m).1
    obtain ⟨s,j,rfl⟩ := List.mem_map.mp t
    have h := List.mem_filter.mp u
    exact increase_grants (ih _ j) h.1 (open_iff.mp h.2)

theorem fees_preserved (g : Grants P X w r) (limit : Limited P X M) :
    ∃ t ∈ quotes P w M X, costs t=costs r ∧ reward r ≤ reward t := by
  induction X generalizing r with
  | nil =>
    have b := g.assigns.length_eq
    rw [List.length_map,List.length_nil] at b
    obtain rfl := List.eq_nil_of_length_eq_zero b
    exact ⟨[],.head _,rfl,Rat.le_refl⟩
  | cons x l ih =>
    obtain ⟨p,u,m,open0,e,t⟩ := split_grants g
    obtain ⟨t',member,same,price⟩ := ih t (limit.sub (fun _ k => .tail x k))
    let q := (x,p)::t'
    have ok : q ∈ issue P w x (quotes P w M l) :=
      List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨m,open_iff.mpr open0⟩,List.mem_map.mpr ⟨t',member,rfl⟩⟩
    have id : costs q=costs r := by
      unfold costs expense reserve
      have v := Prod.mk.inj same
      rw [Join.total_perm e,Join.total_perm e]
      unfold q;rw [totalBits,totalBits,totalBits,totalBits]
      exact Prod.ext (congrArg (_+·) v.1) (congrArg (_+·) v.2)
    have money : reward r ≤ reward q := by
      unfold reward;rw [sum_perm e]
      exact Rat.add_le_add_left.mpr price
    have key : costs q ∈ quoteKeys (l.length+1) M := by
      rw [id,quoteKeys,Geo.cart_mem,costs]
      exact ⟨bins_mem.mpr (g.fees limit).1,bins_mem.mpr (g.fees limit).2⟩
    obtain ⟨a,k,j,b⟩ := shelf_dominates (fun r => -reward r) ok key
    exact ⟨_,k,j.trans id,by grind⟩

end OnlineRTSP.Route
