import Candidate.SameGroup
import Candidate.CoefficientWidth
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

theorem coeff_narrow (m : syntaxOK c=true) : width c.t ≤ 32 ∧ width c.a ≤ 32 := by
  obtain ⟨_,t,_,a,_⟩ := of_decide_eq_true m
  have charge (n : Nat) (k : n ≤ 20000) : width ((n:Rat)/10000) ≤ 32 := by
    have v := width_div (n:Rat) 10000
    rw [Polytope.width_nat] at v
    have u : digits 20000+width 10000≤32 := by decide +kernel
    have := digits_mono k;omega
  exact ⟨charge _ t,charge _ (by omega)⟩

theorem rat_limits : width 0≤1 ∧ width 1≤1 ∧ width 2≤2 ∧ width 64≤7 ∧
    width pivot≤16 ∧ width (1/2)≤2 := by decide +kernel

theorem part_bound (a : syntaxOK c=true) (R b r : Rat) :
    width (part c R b r) ≤ width b+2*width R+width r+70 := by
  have v := (coeff_narrow a).1
  have j := width_div b R
  have k := width_div r R
  rw [part,Code.q];split
  · have := width_sub (b/R) c.t
    have := width_div (b/R-c.t) (r/R)
    have := width_add c.t ((b/R-c.t)/(r/R))
    omega
  · split
    · have := width_mul c.t (b/R);omega
    · omega

theorem debited (j : 0 < R) (a : 0 < r) (c : Code) (b : Rat) :
    b-part c R b r*r=
      if c.tag=6 then c.t*(R-r) else if c.tag=7 then b*(1-c.t*r/R) else b-c.t*r := by
  rw [part,Code.q];split
  · have e := Rat.div_mul_cancel (a:=r) (Rat.ne_of_gt j)
    have x : r/R≠0 := by intro w;rw [w,Rat.zero_mul] at e;grind
    have u := Rat.div_mul_cancel (a:=b/R-c.t) x
    have v := congrArg (fun t => t*R) u
    have d := Rat.div_mul_cancel (a:=b) (Rat.ne_of_gt j)
    rw [Rat.mul_assoc,e] at v
    grind
  · split
    · simp only [Rat.div_def];grind
    · rfl

theorem part_slim (j : 0 < R) (k : 0 < r) (a : syntaxOK c=true) (b : Rat) :
    width (b-part c R b r*r) ≤ width b+width R+width r+38 := by
  have v := (coeff_narrow a).1
  rw [debited j k]
  split
  · have := width_mul c.t (R-r);have := width_sub R r;omega
  · have m := width_mul c.t r
    split
    · have := rat_limits.2.1
      have := width_div (c.t*r) R
      have := width_sub 1 (c.t*r/R)
      have := width_mul b (1-c.t*r/R);omega
    · have := width_sub b (c.t*r);omega

theorem flat_slim (R b r : Rat) :
    width (b-b/R*r) ≤ width b+width R+width r+2 := by
  have eq : b-b/R*r=b*(1-r/R) := by simp only [Rat.div_def];grind
  have := rat_limits.2.1
  have := width_div r R;have := width_sub 1 (r/R);have := width_mul b (1-r/R)
  rw [eq];omega

theorem delayed_size (b R : Rat) : width (delayed b R)≤max (width b) (width R+2) := by
  have := width_div R 2;have := rat_limits.2.2.1;have := width_min b (R/2)
  unfold delayed;omega

end OnlineRTSP.Listing

