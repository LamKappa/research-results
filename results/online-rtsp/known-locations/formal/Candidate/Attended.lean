import Candidate.StationZero
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

variable {a0 : Station V} {need : Bool} {ep : Refill.Episode V}

theorem Qualified.bare_visit (h : Qualified pool vs a0 R b H) (f : ClosedBook g)
    (strict : ∀ x y, d.d x y=0 → x=y) (π : V → Rat) (time : Rat) (flat : Bool) :
    Refill.Closed d a0.1 a0.2.1 π time (bare g d pool π a0 flat time R b H).1 := by
  rw [bare];split
  · rename_i pos
    exact (allocated f strict h.jobs (h.current pos d π time) flat).visit
  · exact ⟨Drive.noOp ..,List.Perm.refl _⟩

theorem Qualified.bare_known (h : Qualified pool vs a0 R b H) (f : ClosedBook g)
    (strict : ∀ x y, d.d x y=0 → x=y) (time : Rat) (flat : Bool)
    (seen : Drive.See π π' now) :
    Matches now (bare g d pool π a0 flat time R b H) (bare g d pool π' a0 flat time R b H) := by
  rw [bare,bare];split
  · rename_i pos
    exact allot_known f strict h.jobs (h.current pos d π time) flat seen
  · exact matches_self ..

omit [DecidableEq V] in
theorem late_center (p : now<ep.1) (need : Bool) (o : V) (π : V → Rat) (d : Space V) :
    Drive.throughTime now (addCenter o π need ep).2.1=Drive.throughTime now ep.2.1 :=
  Drive.through_ignore _ _ ((check_here d o π need ep.1).1.future p)

omit [DecidableEq V] in
theorem late_area (u : Refill.Closed d o left π time ep) (p : now<ep.1) (need : Bool) :
    Drive.throughTime now (settleArea d o π need ep).2.1=Drive.throughTime now ep.2.1 := by
  have v := u.settle.2.1
  rw [settleArea,late_center (show now<(Refill.finishHere d o π ep).1 by grind) need o π d]
  rw [Refill.finishHere];split
  · rename_i k
    have ok : ∀ x ∈ ep.2.2, π x≤ep.1 := by simpa using k
    exact Drive.through_ignore _ _ ((Drive.carry_run o o d ok).future p)
  · rfl

omit [DecidableEq V] in
theorem known_area (a : Refill.Closed d o left π time out.1)
    (j : Refill.Closed d o left π' time alt.1)
    (seen : Drive.See π π' now) (c : Matches now out alt)
    (b : Matches now alt out) (need : Bool) :
    Matches now (settleArea d o π need out.1,out.2)
      (settleArea d o π' need alt.1,alt.2) := by
  by_cases p : out.1.1≤now
  · have k := c.2 p;subst alt
    have eq : Refill.finishHere d o π out.1=Refill.finishHere d o π' out.1 := by
      simp only [Refill.finishHere,fun x => seen x _ p]
    rw [settleArea,settleArea,←eq]
    let t := Refill.finishHere d o π out.1
    by_cases done : t.1≤now
    · have e : addCenter o π need t=addCenter o π' need t := by
        simp only [addCenter,checkCenter,unpaidCenter,Drive.center_same done seen,seen o _ done]
      change Matches now (addCenter o π need t,out.2) (addCenter o π' need t,out.2)
      rw [e];exact matches_self ..
    · have t0 : now<t.1 := by grind
      exact ⟨(late_center t0 need o π d).trans (late_center t0 need o π' d).symm,
        fun q => False.elim (done q)⟩
  · have n : now<alt.1.1 := by
      by_cases e : alt.1.1≤now
      · rw [b.2 e] at e;contradiction
      · grind
    exact ⟨(late_area a (by grind : now<out.1.1) need).trans
      (c.1.trans (late_area j n need).symm),fun e => False.elim (p (Rat.le_trans a.settle.2.1 e))⟩

theorem Qualified.same (h : Qualified pool vs a0 R b H) (f : ClosedBook g)
    (strict : ∀ x y, d.d x y=0 → x=y) (time : Rat) (flat : Bool)
    (seen : Drive.See π π' now) :
    Matches now (handle g d pool π a0 flat time R b H) (handle g d pool π' a0 flat time R b H) :=
  known_area (h.bare_visit f strict π time flat) (h.bare_visit f strict π' time flat)
    seen (h.bare_known f strict time flat seen) (h.bare_known f strict time flat seen.reverse) _

end OnlineRTSP.Listing

