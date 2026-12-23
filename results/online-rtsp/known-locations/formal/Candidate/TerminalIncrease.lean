import Candidate.GroupIncrease
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

theorem room_height {u v r q a h : Nat} 
    (r0 : r≤M) (a0 : a≤M) (q0 : q≤v+4*M)
    (done : h ≤ u+actionCap*(M+r+q+a)+8*(M+v)) :
    h≤u+fullCap*(M+v) := by
  rw [show actionCap=21267647932558653966460912964485513216 by decide +kernel] at done
  rw [show fullCap=5444517870735015415413993718908291383296 by decide +kernel];omega

theorem ordinary_height {b x : Nat} (k : x ≤ b+4*M) : x≤b+fullCap*M := by
  have u := Nat.mul_le_mul_right M (show 4≤fullCap by decide +kernel)
  omega

omit [DecidableEq V] in
theorem exit_height {delay : Rat} (r0 : width r≤M)
    (a0 : width a≤M) (q0 : width q≤width b+4*M)
    (main : width z.1.1.1≤width time+unitSize M r q a ∧ width z.2.2≤width H+unitSize M r q a)
    (pay : width B≤width b+4*M)
    (cap : width K≤width z.2.2+8*(M+width b))
    (later : width delay+1≤8*(M+width b)) (m : Bool) (l : Journal) :
    Increase fullCap M time b H (finish z delay m B K l) := by
  obtain ⟨first,last⟩ := main
  refine ⟨room_height r0 a0 q0 ?_,ordinary_height pay,room_height r0 a0 q0 ?_⟩
  · exact Nat.le_trans (width_add z.1.1.1 delay) (by unfold unitSize at first;omega)
  · change width K ≤ _
    unfold unitSize at last;omega

theorem Scale.cut_height (v : Scale d pool M) (st : Refill.Standing pool vs left o)
    (cur : Current R b H r W) (h : width R≤M) (a : width r≤M) (π : V → Rat) (time : Rat) :
    Increase fullCap M time b H (cutoffVisit d pool o π left time R b H r) := by
  have v0 := v.large;have vn := rat_limits.1
  have plan := v.outgoing st (basic_offer cur.valid Rat.le_refl (by decide +kernel)) π time H
  have lim := delayed_size b (R-r);have := width_sub R r
  have k := width_sub (b-0*r) (delayed b (R-r))
  have := width_mul 0 r;have := width_sub b (0*r)
  exact exit_height (time:=time) (b:=b) a (by omega) (by omega) plan
    (by omega) (by omega) (by omega) false []

theorem Scale.blanket_height (v : Scale d pool M) (st : Refill.Standing pool vs left o)
    (cur : Current R b H r W) (h : width R≤M) (a : width r≤M) (π : V → Rat) (time : Rat) :
    Increase fullCap M time b H (blanketVisit d pool o π left time R b H r) := by
  have v0 := v.large;have vn := rat_limits.1
  have plan := v.outgoing st (uniform_action cur) π time H
  have := flat_slim R b r;have := width_div b R
  have e : width (b-b/R*r-(b-b/R*r))≤1 := by rw [Rat.sub_self];exact vn
  exact exit_height (time:=time) (b:=b) a (by omega) (by omega) plan
    (by omega) (by omega) (by omega) true _

theorem Scale.charge_height (v : Scale d pool M) (st : Refill.Standing pool vs left o)
    (u : Chosen R b H r W c) (tag : 4<c.tag) (h : width R≤M) (a : width r≤M)
    (π : V → Rat) (time : Rat) :
    Increase fullCap M time b H (chargeVisit d pool o π left time R b H r c) := by
  have v0 := v.large;have vn := rat_limits.1
  have plan := v.outgoing st (u.sold tag).2 π time H
  let z := Refill.follow d pool o left false (part c R b r) c.a r H π time
  let D := b-part c R b r*r
  let B := delayed D (R-r)
  have rate := part_bound u.bounds R b r;have alpha := (coeff_narrow u.bounds).2
  have k : width D≤width b+width R+width r+38 := part_slim u.live.context.pos u.live.valid u.bounds b
  have y : width B≤max (width D) (width (R-r)+2) := delayed_size D (R-r)
  have := width_sub R r;have := width_sub D B
  have := width_sub z.2.2 D;have := width_add (z.2.2-D) B
  have := width_max 0 (z.2.2-D+B)
  exact exit_height (z:=z) (K:=balance z.2.2 D (R-r)) (B:=B) (delay:=D-B)
    (time:=time) (b:=b) a (by omega) (by omega) plan
    (by omega) (by change width (max 0 (z.2.2-D+B))≤_;omega) (by omega) (locked c.j) _

end OnlineRTSP.Listing

