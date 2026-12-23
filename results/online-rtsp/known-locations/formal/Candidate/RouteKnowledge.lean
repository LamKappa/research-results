import Candidate.WalkCost
import Candidate.Attended
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}
variable {a0 : Station V} {stations rest : List (Station V)}
    {parts : V → List V} {home x y : V} {trace : List (Output V)}

def SameTrip (t : Rat) (u v : Trip V) :=
  Drive.throughTime t u.2.1=Drive.throughTime t v.2.1 ∧ (u.1≤t → u=v)

variable {trip tr : Trip V}

omit [DecidableEq V] in
theorem next_leg (m : Matches now out alt) (rev : Matches now alt out)
    (a : Drive.Runs d π x out.1.1 trip.2.1 home trip.1)
    (e : Drive.Runs d π' x alt.1.1 tr.2.1 home tr.1)
    (k : out=alt → SameTrip now trip tr) (t : Rat) :
    SameTrip now (connect x t out trip) (connect x t alt tr) := by
  by_cases b : out.1.1≤now
  · obtain ⟨u,v⟩ := k (m.2 b)
    have h := m.2 b
    subst alt
    refine ⟨Drive.through_attach _ (Drive.through_attach _ u),?_⟩
    exact fun e => congrArg (connect x t out) (v e)
  · have j : now<alt.1.1 := by
      by_cases h : alt.1.1≤now
      · rw [rev.2 h] at h;contradiction
      · grind
    have i := a.future (show now<out.1.1 by grind)
    have n := e.future j
    have p := (Drive.through_ignore now out.1.2.1 i).trans
      (m.1.trans (Drive.through_ignore now alt.1.2.1 n).symm)
    exact ⟨Drive.through_attach _ p,fun end0 => False.elim (b (Rat.le_trans a.later end0))⟩

theorem trip_known (f : ClosedBook g) (strict : ∀ x y, d.d x y=0 → x=y)
    (data : Admissible pool parts stations) (z : Feasible stations b H)
    (home x : V) (time : Rat) (flat : Bool) (seen : Drive.See π π' now) :
    SameTrip now (walk g d pool π home stations x time flat b H)
      (walk g d pool π' home stations x time flat b H) := by
  induction stations generalizing x time flat b H with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons a l ih =>
    let u := time+d.d x a.1
    have h := data.here z
    have m := h.same f strict u flat seen
    have v := h.same f strict u flat seen.reverse
    have j := h.work f strict π u flat
    have k := h.work f strict π' u flat
    let A := handle g d pool π a flat u (sizeOfList (a::l)) b H
    let B := handle g d pool π' a flat u (sizeOfList (a::l)) b H
    have p := (execution f strict data.tail j.remaining π home a.1 A.1.1 A.2.1).visits.1
    have q := (execution f strict data.tail k.remaining π' home a.1 B.1.1 B.2.1).visits.1
    rw [walk,walk]
    refine next_leg m v p q ?_ time
    intro e
    unfold A B
    rw [←e]
    exact ih data.tail j.remaining ..

end OnlineRTSP.Listing

