import Candidate.DirectedPaths
import Candidate.Exhausted
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable {a b l : List V}


theorem flight_nn (cost : Nonnegative vs w) (root : x ∈ vs) (incl : a ⊆ vs) : 0 ≤ flight w x a :=
  nn_sum (fun _ m => cost _ (moves_local root incl _ m))

theorem bypass (cost : Nonnegative vs w) (h : l ⊆ vs) (x y : V) :
    ∃ a, a.Nodup ∧ a ⊆ l ∧ flight w x (a++[y]) ≤ flight w x (l++[y]) := by
  induction l generalizing x with
  | nil => exact ⟨[],List.nodup_nil,fun _ m => m,Rat.le_refl⟩
  | cons i l ih =>
    have q := h (List.mem_cons_self ..)
    obtain ⟨a,nd,k,c⟩ := ih (fun _ m => h (.tail _ m)) i
    rw [List.cons_append,flight_cons]
    by_cases hit : i ∈ a
    · obtain ⟨u,t,eq⟩ := List.mem_iff_append.mp hit
      rw [eq] at nd k c
      have sub : u++[i] ⊆ vs := by
        intro v m
        apply h;apply List.mem_cons_of_mem;apply k
        rcases List.mem_append.mp m with r|r
        · exact List.mem_append_left _ r
        · exact List.mem_append_right _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp r)))
      have atTail := (List.nodup_append.mp nd).2.1
      have len := flight_nn cost q sub
      have route : (u++i::t)++[y]=(u++[i])++(t++[y]) := by simp
      rw [route,flight_join,Route.via_endpoint] at c
      refine ⟨i::t,atTail,fun _ m => .tail _ (k (List.mem_append_right _ m)),?_⟩
      rw [List.cons_append,flight_cons];grind
    · refine ⟨i::a,List.nodup_cons.mpr ⟨hit,nd⟩,?_,?_⟩
      · intro v m;rcases List.mem_cons.mp m with rfl|r
        · exact .head _
        · exact .tail _ (k r)
      · exact Rat.add_le_add_left.mpr c

def links (vs : List V) (w : Edge V → Rat) (x y : V) := hops vs w vs.length x y
def spanCost (vs : List V) (w : Edge V → Rat) (e : Edge V) :=
  flight w e.1 (links vs w e.1 e.2)

theorem travel (w : Edge V → Rat) (x : V) (target : y ∈ vs) :
    links vs w x y ⊆ vs ∧ endpoint x (links vs w x y)=y ∧
    (links vs w x y).length ≤ vs.length+1 := hops_stays w x target _

theorem nonneg_links (cost : Nonnegative vs w) (sub : u ⊆ vs) : Nonnegative u (spanCost vs w) :=
  fun _ m => flight_nn cost (sub m.1) (travel _ _ (sub m.2)).1

theorem budget_links (clean : vs.Nodup) (cost : Nonnegative vs w) (h : l ⊆ vs) (x y : V) :
    spanCost vs w (x,y) ≤ flight w x (l++[y]) := by
  classical
  obtain ⟨a,nd,k,c⟩ := bypass cost h x y
  have s := List.Subset.trans k h
  have len : a.length ≤ vs.length := by
    rw [←(Join.use_bits clean nd s).length_eq];exact List.length_filter_le ..
  exact Rat.le_trans (hops_low w _ _ s _ len) c

end OnlineRTSP.Branch
