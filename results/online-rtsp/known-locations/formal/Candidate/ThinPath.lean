import Candidate.RouteClosure
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable {a b l : List V}


theorem hops_end (vs : List V) (w : Edge V → Rat) (x y : V) (n : Nat) :
    ∃ t, hops vs w n x y=t++[y] := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    have z : hops vs w (n+1) x y ∈ possibilities vs (hops vs w n) y := cheapest_mem ..
    rcases List.mem_cons.mp z with e|f
    · exact ⟨[],e⟩
    · obtain ⟨i,_,e⟩ := List.mem_map.mp f
      obtain ⟨t,q⟩ := ih i
      exact ⟨i::t,by rw [←e,q];rfl⟩

theorem straight (nd : vs.Nodup) (cost : Nonnegative vs w) (x y : V) :
    spanCost vs w (x,y) ≤ w (x,y) := by
  have v := budget_links nd cost (l:=[]) (by simp) x y
  change _ ≤ w (x,y)+0 at v;grind

theorem first_link (nd : vs.Nodup) (cost : Nonnegative vs w) (m : y ∈ vs) (b : z ∈ vs) (x : V) :
    spanCost vs w (x,z) ≤ w (x,y)+spanCost vs w (y,z) := by
  obtain ⟨v,h⟩ := hops_end vs w y z vs.length
  change links vs w y z=v++[z] at h
  have sub : y::v ⊆ vs := by
    intro i inside;rcases List.mem_cons.mp inside with rfl|p
    · exact m
    · exact (travel w y b).1 (by rw [h];exact List.mem_append_left _ p)
  have t := budget_links nd cost sub x z
  rw [List.cons_append,flight_cons,←h] at t;exact t

theorem portal_entry (nd : vs.Nodup) (cost : Nonnegative vs w)
    (m : x ∈ vs) (n : y ∈ vs) (sub : l ⊆ vs) :
    flight (spanCost vs w) x l ≤ w (x,y)+flight (spanCost vs w) y l := by
  cases l with
  | nil => rw [flight_nil,flight_nil,Rat.add_zero];exact cost _ ⟨m,n⟩
  | cons z l =>
    have := first_link nd cost n (sub (.head _)) x
    rw [flight_cons,flight_cons];grind

theorem transfer_path (nd : vs.Nodup) (cost : Nonnegative vs w)
    (a : x ∈ vs) (sub : l ⊆ vs) (keep : V → Bool) :
    flight (spanCost vs w) x (l.filter keep) ≤ flight w x l := by
  induction l generalizing x with
  | nil => exact Rat.le_refl
  | cons y l ih =>
    have n := sub (List.mem_cons_self ..)
    have p : l ⊆ vs := fun _ m => sub (.tail _ m)
    have c := ih n p
    rw [flight_cons,List.filter_cons]
    split
    · rw [flight_cons];have := straight nd cost x y;grind
    · exact Rat.le_trans (portal_entry nd cost a n (fun _ m => p (List.mem_filter.mp m).1))
        (Rat.add_le_add_left.mpr c)

end OnlineRTSP.Branch
