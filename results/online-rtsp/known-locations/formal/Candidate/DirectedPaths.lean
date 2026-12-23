import Candidate.Directed
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable {a b l : List V}

def flight (w : Edge V → Rat) (x : V) (a : List V) := sumOn (moves x a) w

theorem flight_nil (w : Edge V → Rat) (x : V) : flight w x []=0 := rfl

theorem flight_cons (w : Edge V → Rat) (x y : V) (a : List V) :
    flight w x (y::a)=w (x,y)+flight w y a := rfl

theorem flight_join (w : Edge V → Rat) (x : V) (a b : List V) :
    flight w x (a++b)=flight w x a+flight w (endpoint x a) b := by
  rw [flight,moves_join,sum_append];rfl

def possibilities (vs : List V) (m : V → V → List V) (y : V) :=
  [y] :: vs.map (fun i => i::m i y)

def best (vs : List V) (w : Edge V → Rat) (x y : V) (m : V → V → List V) :=
  cheapest (flight w x) [y] (vs.map (fun i => i::m i y))

def hops (vs : List V) (w : Edge V → Rat) : Nat → V → V → List V
  | 0,_,y => [y]
  | n+1,x,y => best vs w x y (hops vs w n)

theorem hops_stays (w : Edge V → Rat) (x : V) (m : y ∈ vs) (n : Nat) :
    hops vs w n x y ⊆ vs ∧ endpoint x (hops vs w n x y)=y ∧
    (hops vs w n x y).length ≤ n+1 := by
  induction n generalizing x with
  | zero => exact ⟨fun _ v => (List.mem_singleton.mp v).symm ▸ m,rfl,Nat.le_refl _⟩
  | succ n ih =>
    have z : hops vs w (n+1) x y ∈ possibilities vs (hops vs w n) y := cheapest_mem ..
    rcases List.mem_cons.mp z with e|f
    · rw [e];exact ⟨fun _ v => (List.mem_singleton.mp v).symm ▸ m,rfl,by simp⟩
    · obtain ⟨i,p,e⟩ := List.mem_map.mp f
      obtain ⟨k,r,l⟩ := ih i
      rw [←e]
      refine ⟨?_,r,Nat.succ_le_succ l⟩
      intro j t;rcases List.mem_cons.mp t with rfl|u
      · exact p
      · exact k u

theorem hops_low (w : Edge V → Rat) (x y : V) (inc : l ⊆ vs) (n : Nat) (length : l.length ≤ n) :
    flight w x (hops vs w n x y) ≤ flight w x (l++[y]) := by
  induction n generalizing x l with
  | zero =>
    have eq := List.eq_nil_of_length_eq_zero (by omega : l.length=0)
    rw [eq];exact Rat.le_refl
  | succ n ih =>
    change flight w x (cheapest (flight w x) [y] _) ≤ _
    cases l with
    | nil => exact cheapest_le _ _ _ (.head _)
    | cons i l =>
      have m : i::hops vs w n i y ∈ possibilities vs (hops vs w n) y :=
        .tail _ (List.mem_map.mpr ⟨i,inc (.head _),rfl⟩)
      have b := ih i (fun j v => inc (.tail _ v)) (by simp only [List.length_cons] at length;omega)
      exact Rat.le_trans (cheapest_le _ _ _ m) (Rat.add_le_add_left.mpr b)

end OnlineRTSP.Branch
