import Candidate.Offline2087.District
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V} {r : C × V}
    {K Q : Nat} {A B : Rat}

variable {l : List (Side V)} {U : Side V}

theorem sole (g : Routes C V) (dis : l.Pairwise separate)
    (m : U∈l) (t : internal U e=true) :
    List.count e (l.flatMap fun s => inner s g)=List.count e g := by
  have u : U e.2.1=true ∧ U e.2.2=true := by simpa [internal] using t
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨p,w⟩ := List.pairwise_cons.mp dis
    rw [List.flatMap_cons,List.count_append]
    rcases List.mem_cons.mp m with rfl|m
    · have z : e∉l.flatMap (fun s => inner s g) := by
        intro k;obtain ⟨i,q,j⟩ := List.mem_flatMap.mp k
        have x := (inner_iff.mp j).2.1
        have y := p i q e.2.1 u.1
        grind
      rw [List.count_eq_zero.mpr z,Nat.add_zero,inner,List.count_filter t]
    · have z : e∉inner a g := fun k => by
        have x := (inner_iff.mp k).2.1
        have y := p U m e.2.1 x;have := u.1;grind
      rw [List.count_eq_zero.mpr z,Nat.zero_add,ih w m]

theorem District.split (k : District T l) (g : Routes C V) :
    (inner T g).Perm (exterior g T l++l.flatMap fun s => inner s g) := by
  apply List.perm_iff_count.mpr
  intro e
  rw [List.count_append]
  by_cases u : e ∈ inner T g
  · obtain ⟨m,t⟩ := (k.cover _).mp (inner_iff.mp u).2.1
    obtain ⟨v,x⟩ := t
    by_cases p : outside l e.2=true
    · have z : e ∉ l.flatMap (fun s => inner s g) := by
        intro z;obtain ⟨b,q,c⟩ := List.mem_flatMap.mp z
        obtain ⟨_,j,n⟩ := inner_iff.mp c
        have d : b e.2.2=false := (k.alien (y:=e.2.2) q j).mp p
        grind
      rw [List.count_eq_zero.mpr z,Nat.add_zero,exterior]
      exact (List.count_filter (p:=fun e => outside l e.2) (a:=e) p).symm
    · have z : e∉exterior g T l := fun q => p (List.mem_filter.mp q).2
      have v' : m e.2.2=true := by cases a : m e.2.2 <;> first | rfl | exact False.elim (p ((k.alien v x).mpr a))
      have i : internal T e=true := (List.mem_filter.mp u).2
      rw [List.count_eq_zero.mpr z,Nat.zero_add,sole g k.disjoint v (e:=e)
        (by simp [internal,x,v']),inner,List.count_filter i]
  · have z : e∉exterior g T l := fun m => u (List.mem_filter.mp m).1
    have y : e∉l.flatMap (fun s => inner s g) := by
      intro m;obtain ⟨i,q,v⟩ := List.mem_flatMap.mp m
      obtain ⟨a,b,c⟩ := inner_iff.mp v
      exact u (inner_iff.mpr ⟨a,k.sub q _ b,k.sub q _ c⟩)
    rw [List.count_eq_zero.mpr u,List.count_eq_zero.mpr z,List.count_eq_zero.mpr y]

variable {ps : List (Side V × Routes C V)}
theorem compose (v : Legal f S p g) (d : WithinSet T S)
    (k : District T (ps.map Prod.fst))
    (a : ∀ u∈ps, Fits f u.1 (doors p g u.1) (inner u.1 g) u.2) :
    Fits f T (doors p g T) (inner T g)
      (exterior g T (ps.map Prod.fst) ++ ps.flatMap Prod.snd) := by
  have r (x) (m : x∈ps) : x.1∈ps.map Prod.fst := List.mem_map.mpr ⟨_,m,rfl⟩
  have z : Assembly f T (doors p g T) (inner T g) (exterior g T (ps.map Prod.fst))
      (ps.map (patch p g)) := by
    refine ⟨inner_legal v d,?_,?_,?_,?_,?_,?_⟩
    · have e := k.split g
      rw [List.flatMap_map] at e
      rw [old,List.flatMap_map]
      exact e
    · intro u m b n x y t
      obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
      obtain ⟨j,f,rfl⟩ := List.mem_map.mp n
      exact congrArg (patch p g) (apart Prod.fst (List.pairwise_map.mp k.disjoint) h f y t)
    · intro x;rw [k.cover]
      simp only [List.mem_map,patch];grind
    · intro u m i x
      obtain ⟨z,h,rfl⟩ := List.mem_map.mp m
      exact k.seam (r z h)
    · intro u m
      obtain ⟨z,h,rfl⟩ := List.mem_map.mp m
      exact inner_legal v (fun x t => d _ (k.sub (r z h) x t))
    · intro u m
      obtain ⟨z,h,rfl⟩ := List.mem_map.mp m
      exact a _ h
  have out := z.valid
  rw [now,List.flatMap_map] at out
  exact out
end Offline2087.Blocks
