import Candidate.MarkerShare
import Candidate.VirtualPrice
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}


def familyCost (d : Space V) (F : Branch.Family V) := sumOn (Branch.carried F) (fare d)

omit [DecidableEq V] in
theorem family_cons (d : Space V) (x : V) (l : List V) (F : Branch.Family V) :
    familyCost d ((x,l)::F)=length d x l+familyCost d F := by
  rw [familyCost,Branch.carried,List.flatMap_cons,sum_append];rfl

omit [DecidableEq V] in
theorem family_pair (d : Space V) (F G : Branch.Family V) :
    familyCost d (F++G)=familyCost d F+familyCost d G := by
  rw [familyCost,Branch.carried,List.flatMap_append,sum_append];rfl

structure Collected (d : Space V) (se : List (Ball V)) (t : Stage V) (a : Ball V)
    (fixed : List V) (x : V) (l : List V) (F : Branch.Family V) : Prop where
  roots : ∀ z ∈ F, z.1 ∈ fixed
  jobs : ∀ z ∈ x::l, house d se t z=some a → ∃ u ∈ F, z ∈ u.2
  head : house d se t x=some a →
    ∃ r path rest, F=(r,path)::rest ∧ endpoint r path=x

omit [DecidableEq V] in
theorem Collected.pass (h : Collected d se t a fixed y l F) (miss : house d se t x≠some a) :
    Collected d se t a fixed x (y::l) F := by
  refine ⟨h.roots,?_,fun n => False.elim (miss n)⟩
  intro z m h0
  rcases List.mem_cons.mp m with rfl|m
  · contradiction
  · exact h.jobs _ m h0

omit [DecidableEq V] in
theorem Collected.attach (h : Collected d se t a fixed y l F)
    {r : V} (m : r ∈ fixed) (x : V) :
    Collected d se t a fixed x (y::l) ((r,[x])::F) := by
  refine ⟨?_,?_,fun _ => ⟨_,_,_,rfl,rfl⟩⟩
  · intro v n;rcases List.mem_cons.mp n with rfl|n
    · exact m
    · exact h.roots _ n
  · intro z n ok;rcases List.mem_cons.mp n with rfl|n
    · exact ⟨_,.head _,.head _⟩
    · obtain ⟨u,k,t⟩ := h.jobs z n ok;exact ⟨_,.tail _ k,t⟩

omit [DecidableEq V] in
theorem Collected.prepend (h : Collected d se t a fixed y l F)
    (ok : house d se t y=some a) (x : V) :
    ∃ G, Collected d se t a fixed x (y::l) G ∧ familyCost d G=familyCost d F + d.d x y := by
  obtain ⟨r,z,k,rfl,tip⟩ := h.head ok
  refine ⟨(r,z++[x])::k,⟨?_,?_,fun _ => ⟨_,_,_,rfl,Route.via_endpoint ..⟩⟩,?_⟩
  · intro v m;rcases List.mem_cons.mp m with rfl|m
    · exact h.roots (r,z) (.head _)
    · exact h.roots _ (.tail _ m)
  · intro v m inside
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,.head _,List.mem_append_right _ (.head _)⟩
    obtain ⟨p,u,w⟩ := h.jobs v m inside
    rcases List.mem_cons.mp u with rfl|u
    · exact ⟨_,.head _,List.mem_append_left _ w⟩
    · exact ⟨_,.tail _ u,w⟩
  · rw [family_cons,family_cons,length_join,tip,next_length,empty_length,d.symm y x];grind

theorem extend_inside (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (a : Ball V) (x y : V) (l : List V) :
    internalUse d se s t o (moves x (y::l)) a=
      sumOn (innerEdge d se s t o a (x,y)) (fare d)+internalUse d se s t o (moves y l) a := by
  rw [internalUse,moves,List.flatMap_cons,sum_append];rfl

end OnlineRTSP.Geo
