import Candidate.SolveAll
namespace OnlineRTSP.Route
open Network

variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}

variable {o : V} {l : List V} {spec : Accuracy}

def zeroTicket : Ticket := (false,0,0,0,0,0)
def factor : Nat := 10^22
def resolution (n : Nat) := factor*(n+1)
def places (n : Nat) := 8*n+4
def oneGrid (d : Space V) (X : List V) := Geo.diameter d X/(resolution X.length:Rat)
def plain (d : Space V) (X : List V) : Rules V :=
  ⟨d,oneGrid d X,fun _ => false,fun _ => [zeroTicket]⟩

theorem resolution_pos (n : Nat) : 0<(resolution n:Rat) :=
  Rat.natCast_pos.mpr (Nat.mul_pos (show 0<factor by decide +kernel) (Nat.zero_lt_succ _))

theorem oneGrid_eq (d : Space V) (X : List V) :
    oneGrid d X * (resolution X.length:Rat)=Geo.diameter d X :=
  Rat.div_mul_cancel (Rat.ne_of_gt (resolution_pos _))

theorem oneGrid_pos (m : 0<Geo.diameter d X) : 0<oneGrid d X := by
  apply (Rat.mul_lt_mul_right (resolution_pos X.length)).mp
  rw [oneGrid_eq,Rat.zero_mul];exact m

theorem ticks_limit {P : Rules V} (grid : 0<P.grid)
    {M : Nat} (a : Arc V) (cheap : distance P.space a ≤ (M:Rat)*P.grid) (c : Color) :
    ticks P c a ≤ M := by
  have f : exactFare P.space c a ≤ distance P.space a := by
    unfold exactFare;split
    · exact Rat.le_refl
    · exact nonneg ..
  have t : (exactFare P.space c a/P.grid).ceil ≤ (M:Int) := by
    apply Rat.ceil_le_iff.mpr
    rw [Rat.intCast_natCast]
    apply Rat.le_of_mul_le_mul_right _ grid
    rw [Rat.div_mul_cancel (Rat.ne_of_gt grid)]
    exact Rat.le_trans f cheap
  unfold ticks;omega

theorem plain_cost (m : 0<Geo.diameter d X) :
    Limited (plain d X) X (resolution X.length) := by
  constructor
  · intro a x y c
    apply ticks_limit (oneGrid_pos m)
    change d.d a.2.1 a.2.2 ≤ (resolution X.length:Rat)*oneGrid d X
    rw [Rat.mul_comm,oneGrid_eq]
    exact Geo.diameter_bound _ x y
  · rintro ⟨x,t⟩ _ p
    have h : t=zeroTicket := List.mem_singleton.mp p
    subst t;exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem via_pos (d : Space V) (x y : V) (l : List V) : 0 ≤ via d x y l :=
  nn_sum (fun _ _ => d.pos ..)

theorem via_endpoint (x y : V) (l : List V) : endpoint x (l++[y])=y := by
  rw [endpoint_join];rfl

theorem via_diameter (h : (o::l).Perm X) (d : Space V) :
    Geo.diameter d X ≤ via d o o l := by
  have twice (a) (m : a ∈ X) : d.d o a+d.d a o ≤ via d o o l := by
    have hm : a ∈ o::(l++[o]) :=
      List.mem_append_left [o] (h.symm.subset m)
    have k := distance_bound d a hm
    rw [via_endpoint] at k
    exact k
  apply Geo.diameter_le d (via_pos ..)
  intro x hx y hy
  have := twice x hx;have := twice y hy
  have := d.symm x o;have := d.symm y o;have := d.tri x o y;grind

theorem zero_price (nd : (o::l).Perm X) (z : Geo.diameter d X=0) :
    via d o o l=0 := by
  have home := nd.subset (List.mem_cons_self ..)
  have loc : Local X (moves o (l++[o])) := moves_local home (by
    intro i m
    rcases List.mem_append.mp m with h|h
    · exact nd.subset (.tail _ h)
    · rw [List.mem_singleton] at h;exact h.symm ▸ home)
  unfold via length
  rw [←all_zero (moves o (l++[o]))]
  apply sumOn_congr;intro e m
  have := Geo.diameter_bound d (loc _ m).1 (loc _ m).2
  have := d.pos e.1 e.2
  unfold fare;grind

theorem one_limit (n : Nat) :
    ((7:Rat)*n+2) ≤ (Geo.tau/2)*(resolution n:Rat) := by
  have q : Geo.tau/2*factor=(50:Rat) := by decide +kernel
  rw [resolution,Rat.natCast_mul,←Rat.mul_assoc,q,Rat.natCast_add,Rat.natCast_ofNat]
  have := Rat.natCast_nonneg (a:=n);grind

theorem round_price (h : (o::l).Perm X) (d : Space V) (pos : 0<Geo.diameter d X) :
    (7*(X.length:Rat)+2)*oneGrid d X ≤ Geo.tau/2*via d o o l := by
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (one_limit X.length) (Rat.le_of_lt (oneGrid_pos pos)))
  rw [Rat.mul_assoc,Rat.mul_comm (resolution X.length:Rat),oneGrid_eq]
  exact Rat.mul_le_mul_of_nonneg_left (via_diameter h d) (by have := Geo.tau_pos;grind)

end OnlineRTSP.Route
