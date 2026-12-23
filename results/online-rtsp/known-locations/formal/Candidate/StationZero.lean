import Candidate.WorkStations
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

variable {a0 : Station V}

theorem Qualified.zero (h : Qualified pool vs a0 R b H) (z : a0.2.2.1=0)
    (g : Book) (d : Space V) (π : V → Rat) (time : Rat) (flat : Bool) :
    StationFacts d pool vs π a0 flat time R b H (handle g d pool π a0 flat time R b H) := by
  have v : Refill.Closed d a0.1 a0.2.1 π time (time,[],a0.2.1) :=
    ⟨Drive.noOp ..,List.Perm.refl _⟩
  obtain ⟨c,p,l,x⟩ := settled_area v a0.2.2.2
  let j := settleArea d a0.1 π a0.2.2.2 (time,[],a0.2.1)
  have inactive : ¬0<a0.2.2.1 := by rw [z];grind
  rw [handle,bare,ite_eq_right inactive]
  have lim : b≤(R-a0.2.2.1)/2 := by rw [z];have := h.limit;grind
  refine ⟨c,⟨h.cash,Rat.le_refl,lim,h.credit⟩,?_,x,
    by intro e m;change e∈([]:Journal) at m;contradiction,
    by intro e m;change e∈([]:Journal) at m;contradiction,?_,?_,?_⟩
  · change time+(b-b)≤j.1
    change time≤j.1 at p;grind
  · exact .inr ⟨rfl,rfl⟩
  · intro v
    change nextBill flat R b H (topBasis a0.2.2.1 v) ≤ 0+nextBill flat (R-a0.2.2.1) b H v
    rw [topBasis,ite_eq_right inactive,z,show R-0=R by grind,Rat.zero_add];exact Rat.le_refl
  · change j.1+via d a0.1 a0.1 j.2.2=time+via d a0.1 a0.1 a0.2.1 at l
    change j.1-(time+(b-b))+via d a0.1 a0.1 j.2.2 ≤ a0.2.2.1-0+leak d vs a0
    rw [leak,ite_eq_right inactive,z];grind

theorem Qualified.work (h : Qualified pool vs a0 R b H) (f : ClosedBook g)
    (strict : ∀ x y, d.d x y=0 → x=y) (π : V → Rat) (time : Rat) (flat : Bool) :
    StationFacts d pool vs π a0 flat time R b H (handle g d pool π a0 flat time R b H) := by
  by_cases pos : 0<a0.2.2.1
  · exact h.nonzero pos f strict π time flat
  · exact h.zero (by have := h.positive;grind) g d π time flat

end OnlineRTSP.Listing

