import Candidate.SecantMonotone
namespace OnlineRTSP.Enclose
open Deterministic
variable {i j l h : Int} {a b c x y u v z p q : Rat}

variable {f g t : Band}


def slope (i j : Int) : Band :=
  if 0 ≤ i ∧ 0 ≤ j then pt (i+j) else
  if i ≤ 0 ∧ j ≤ 0 then pt 0 else
  let a := max i j
  let b := max i j-min i j
  ⟨roundLo (a*a) b,roundHi (a*a) b⟩

def Band.secant (f g : Band) : Band :=
  ⟨(slope f.lo g.lo).lo,(slope f.hi g.hi).hi⟩

theorem sign_plus (p : 0 ≤ i) : 0 ≤ read i := by rw [←read_zero];exact read_mono.mpr p
theorem sign_minus (p : i ≤ 0) : read i ≤ 0 := by rw [←read_zero];exact read_mono.mpr p

theorem same_slope (i j : Int) : slope i j=slope j i := by
  rw [slope,slope]
  rw [show max j i=max i j by omega,show min j i=min i j by omega,Int.add_comm j i];grind

theorem mixed_slope (p : 0 < i) (v : j < 0) : (slope i j).good (sec (read i) (read j)) := by
  let D := i-j
  have q : 0<D := by unfold D;omega
  have a := floored (i*i) q
  have b := ceiling (i*i) q
  rw [Rat.intCast_mul] at a b
  have z : read (roundLo (i*i) D)*read D ≤ read i*read i := by unfold read;grind
  have y : read i*read i ≤ read (roundHi (i*i) D)*read D := by unfold read;grind
  have ip := Enclose.positive p
  have jp := sign_minus (Int.le_of_lt v)
  have t := sec_identity (read i) (read j)
  rw [show Deterministic.positive (read i)=read i by unfold Deterministic.positive;grind,
    show Deterministic.positive (read j)=0 by unfold Deterministic.positive;grind,←read_minus,sq,sq] at t
  have e : sec (read i) (read j)*read D=read i*read i := by unfold D;grind
  rw [slope,ite_eq_right (by omega : ¬ (0 ≤ i ∧ 0 ≤ j)),
    ite_eq_right (by omega : ¬ (i ≤ 0 ∧ j ≤ 0)),show max i j=i by omega,show min i j=j by omega]
  exact ⟨Rat.le_of_mul_le_mul_right (e.symm ▸ z) (Enclose.positive q),
    Rat.le_of_mul_le_mul_right (e.symm ▸ y) (Enclose.positive q)⟩

theorem slope_encloses (i j : Int) : (slope i j).good (sec (read i) (read j)) := by
  by_cases p : 0 ≤ i ∧ 0 ≤ j
  · rw [active_sec (sign_plus p.1) (sign_plus p.2),←read_plus,slope,ite_eq_left p]
    exact pt_ok _
  by_cases n : i ≤ 0 ∧ j ≤ 0
  · rw [inactive_sec (sign_minus n.1) (sign_minus n.2),slope,ite_eq_right p,ite_eq_left n]
    exact zero_ok
  by_cases m : 0 < i
  · exact mixed_slope m (by omega)
  · rw [same_slope,sec_skew];exact mixed_slope (by omega) (by omega)

theorem twice_mono (a : x ≤ u) (b : y ≤ v) : sec x y ≤ sec u v := by
  refine Rat.le_trans (sec_up a y) ?_
  rw [sec_skew u y,sec_skew u v];exact sec_up b u

theorem Band.good.sec (h : f.good x) (k : g.good y) :
    (f.secant g).good (Enclose.sec x y) :=
  ⟨Rat.le_trans (slope_encloses ..).1 (twice_mono h.1 k.1),
    Rat.le_trans (twice_mono h.2 k.2) (slope_encloses ..).2⟩

end OnlineRTSP.Enclose
