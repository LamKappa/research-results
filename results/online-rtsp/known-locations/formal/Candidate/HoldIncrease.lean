import Candidate.TerminalIncrease
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

omit [DecidableEq V] in
theorem full_spend {n : Nat} (limit : 100≤M) (t : width z.1.1.1≤width time+3*M)
    (v : width (b-q*r)≤width b+4*M) :
    Increase (depthCap (n+1)) M time b H (spentAll b r q z) := by
  have := rat_limits.1
  have k := Nat.mul_le_mul_right (M+width b) (cap_large (n+1))
  have g := Nat.mul_le_mul_right M (cap_large (n+1))
  constructor
  · change width (z.1.1.1+0)≤_
    rw [Rat.add_zero];omega
  · exact Nat.le_trans v (by omega)
  · change width 0 ≤ _
    omega

theorem after_credit (h : 100≤M) (x : width R≤M) (b H time : Rat) :
    width (pivot*R)≤16*M ∧ width (pivot*R)≤width b+4*M ∧
    width (time+(b-pivot*R))≤width time+4*(M+width b) ∧
    width (nextCredit b H R)≤width H+4*(M+width b) := by
  have := width_mul pivot R;have := width_sub b (pivot*R)
  have := width_add time (b-pivot*R)
  have := width_add H (pivot*R);have := width_sub (H+pivot*R) b
  have := width_max 0 (H+pivot*R-b)
  obtain ⟨a,_,_,_,p,_⟩ := rat_limits
  unfold nextCredit;omega

theorem Scale.hold_delta (m : Scale d pool M) (st : Refill.Standing pool vs left o)
    (u : Chosen R b H r W c) (tag : c.tag=4) (h : width R≤M) (w : width r≤M)
    (π : V → Rat) (time : Rat) :
    let z := attemptHold d pool o π left time R b H r c
    width z.1.1.1≤width time+3*M ∧ width (R-z.2.1)≤16*M ∧ width (r-z.2.1)≤16*M ∧
    width (b-part c R b r*r)≤width b+4*M := by
  have e := u.funded (Nat.le_of_eq tag.symm)
  have a := basic_offer u.live.valid e.1 e.2.1
  have size := m.retaining st a π time H
  let z := attemptHold d pool o π left time R b H r c
  have sh : width (part c R b r) ≤ 32 := by
    have b0 := (coeff_narrow u.bounds).1
    simpa [part,Code.q,tag] using b0
  have p : width z.1.1.1≤width time+width (part c R b r)+width r+M+1 := size.1
  have a0 : width z.2.1≤2*width (part c R b r)+2*width r+M+10 := size.2
  have := part_slim u.live.context.pos u.live.valid u.bounds b
  have := width_sub R z.2.1;have := width_sub r z.2.1;have := m.large
  change _ ∧ width (R-z.2.1)≤_ ∧ width (r-z.2.1)≤_ ∧ _
  constructor
  · change width z.1.1.1≤_;omega
  · omega

end OnlineRTSP.Listing

