import Candidate.Offline2087.RootEuler
import Candidate.Offline2087.RootPosts
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network Blocks Quota Lattice


variable {n m : Nat}
abbrev Road (m : Nat) (I : Input n) := Routes (Color m) (SiteOf I)
abbrev Way (m : Nat) (I : Input n) := Stops (Color m) (SiteOf I)
def entry {C V : Type} (s : Stop C V) := (s.1,s.2.1)
def places {C V : Type} [DecidableEq C] [DecidableEq V] (h : Routes C V) (x : C × V) := x.2::pathOf x.2 (paint h x.1)
def events (I : Input n) (p : 0<upper I) (h : Road m I) (x : Tag m I) :=
  (clients (places h x)).filter fun v =>
    decide (rank (field m I p) ((field m I p).due (some v)) ≤ rank (field m I p) x.1)
def report (I : Input n) (p : 0<upper I) (h : Road m I) (s : List (Tag m I)) :=
  recordFirst (List.finRange (coreN I)) (s.flatMap (events I p h))

variable {I : Input n} {p : 0<upper I} {xs : Orders I} {h g : Road m I} {l : Way m I}
    {a b : SiteOf I} {i : Color m}

def step (I : Input n) (p : 0<upper I) (h : Road m I) (s : Stop (Color m) (SiteOf I))
    (u : Orders I) : Leg (coreN I) :=
  ⟨s.2.2,chrono I s.1,Blocks.price (field m I p) h s.1*stepSize I,u⟩
def ticketPair (I : Input n) (p : 0<upper I) (h : Road m I) (i : Color m) :=
  (chrono I i,Blocks.price (field m I p) h i*stepSize I)
def times (v : Leg n) := (v.atTime,v.bill)
def feasible (I : Input n) (p : 0<upper I) (h : Road m I) (l : Way m I) :=
  ∀ w∈l, ∀ u : Orders I, u.Sublist (events I p h (entry w)) →
    (∀ i∈u, (core I).r i ≤ chrono I w.1) ∧
    walkVia (core I).d w.2.1 w.2.2 u ≤ Blocks.price (field m I p) h w.1*stepSize I

theorem ready (a₀ : m+1=1000000) (q : Fits (field m I p) (fun _ => true) (ports l) g h)
    (j : Joined (paint g) a l b) (nd : (colors l).Nodup) : feasible I p h l := by
  rintro ⟨i,x,y⟩ member u z
  have k := (path q j nd member).2
  refine ⟨?_,?_⟩
  · intro v r
    exact release_ok a₀ p v i (of_decide_eq_true (List.mem_filter.mp (z.subset r)).2)
  · have t : u.Sublist (clients (x::pathOf x (paint h i))) := z.trans List.filter_sublist
    have s := (t.map some).trans (retain (x::pathOf x (paint h i)))
    have r := step_bound I p x y (pathOf x (paint h i)) s
    rw [show via (priced I p) x y (pathOf x (paint h i))=Blocks.price (field m I p) h i from k] at r
    exact r

theorem all_events (q : Fits (field m I p) (fun _ => true) (ports l) g h)
    (j : Joined (paint g) a l b) (nd : (colors l).Nodup) (v : Fin (coreN I)) :
    v ∈ (l.map entry).flatMap (events I p h) := by
  obtain ⟨i,t,u⟩ := q.valid.served (some v) rfl
  obtain ⟨x,m⟩ := q.valid.live u
  obtain ⟨⟨y,z⟩,k,_⟩ := port_iff.mp m
  have e := (path q j nd k).1.includes (some v) u
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨_,k,rfl⟩,
    List.mem_filter.mpr ⟨client_in.mpr e,decide_eq_true t⟩⟩

theorem full_output (q : Fits (field m I p) (fun _ => true) (ports l) g h)
    (j : Joined (paint g) a l b) (nd : (colors l).Nodup) :
    Full (report I p h (l.map entry)) := by
  have m := first_record (List.nodup_finRange (coreN I)) ((l.map entry).flatMap (events I p h))
  exact (List.perm_ext_iff_of_nodup m.2.1 (List.nodup_finRange _)).mpr
    (fun v => ⟨fun _ => List.mem_finRange v,fun n => (m.2.2 _).mpr ⟨n,all_events q j nd v⟩⟩)

theorem legs (j : Joined (paint g) a l b) (atHome : b=none) (ok : feasible I p h l)
    (u : Orders I) (z : u.Sublist ((l.map entry).flatMap (events I p h))) :
    ∃ L, Offline2087.Joined (core I) a L ∧ Offline2087.service L=u ∧
      L.map times=(colors l).map (ticketPair I p h) := by
  induction j generalizing u with
  | nil =>
    have e : u=[] := List.sublist_nil.mp z
    exact ⟨[],atHome,e.symm,rfl⟩
  | @cons a b r i l _ t ih =>
    rw [List.map_cons,List.flatMap_cons] at z
    obtain ⟨v,w,rfl,m,n⟩ := List.sublist_append_iff.mp z
    obtain ⟨L,d,q,x⟩ := ih atHome (fun u k => ok u (.tail _ k)) w n
    obtain ⟨first,cost⟩ := ok (i,a,b) (.head _) v m
    refine ⟨step I p h (i,a,b) v::L,⟨first,cost,d⟩,?_,?_⟩
    · rw [Offline2087.service,List.flatMap_cons];exact congrArg (v++·) q
    · rw [List.map_cons,x];rfl
end Offline2087.Root
