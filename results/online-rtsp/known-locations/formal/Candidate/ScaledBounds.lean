import Candidate.Curve
namespace OnlineRTSP.Enclose
open Deterministic
variable {i j l h : Int} {a b c x y u v z p q : Rat}


def quantum : Int := 327680000000
def read (i : Int) := (i:Rat)/327680000000
def roundLo (n d : Int) := n/d
def roundHi (n d : Int) := -((-n)/d)

theorem read_mono : read i ≤ read j ↔ i ≤ j := by
  have m := (Rat.intCast_le_intCast (a:=i) (b:=j))
  unfold read;grind

theorem read_neg (i : Int) : read (-i)= -read i := by unfold read;rw [Rat.intCast_neg];grind
theorem read_plus (i j : Int) : read (i+j)=read i+read j := by unfold read;rw [Rat.intCast_add];grind
theorem read_minus (i j : Int) : read (i-j)=read i-read j := by unfold read;rw [Rat.intCast_sub];grind
theorem read_unit : read quantum=1 := by decide +kernel
theorem read_zero : read 0=0 := by decide +kernel
theorem read_min (i j : Int) : read (min i j)=min (read i) (read j) := by
  by_cases p : i ≤ j
  · have := read_mono.mpr p;rw [show min i j=i by omega];grind
  · have := read_mono.mpr (show j ≤ i by omega);rw [show min i j=j by omega];grind

theorem read_max (i j : Int) : read (max i j)=max (read i) (read j) := by
  by_cases p : i ≤ j
  · have := read_mono.mpr p;rw [show max i j=j by omega];grind
  · have := read_mono.mpr (show j ≤ i by omega);rw [show max i j=i by omega];grind

theorem q_positive : 0<quantum := by decide +kernel
theorem q_cast : (quantum:Rat)=327680000000 := by decide +kernel

theorem floored (i : Int) (p : 0 < j) : (roundLo i j:Rat)*(j:Rat) ≤ (i:Rat) := by
  rw [←Rat.intCast_mul,Rat.intCast_le_intCast]
  have pos := Int.emod_nonneg i (show j≠0 by omega)
  rw [Int.emod_def] at pos
  unfold roundLo;rw [Int.mul_comm];omega

theorem ceiling (i : Int) (p : 0 < j) : (i:Rat) ≤ (roundHi i j:Rat)*(j:Rat) := by
  have t := floored (-i) p
  unfold roundHi
  rw [Rat.intCast_neg];rw [Rat.intCast_neg] at t;unfold roundLo at t;grind

theorem lower_product (i j : Int) :
    read (roundLo (i*j) quantum) ≤ read i*read j := by
  have m := floored (i*j) q_positive
  rw [Rat.intCast_mul,q_cast] at m
  unfold read;grind

theorem upper_product (i j : Int) :
    read i*read j ≤ read (roundHi (i*j) quantum) := by
  have m := ceiling (i*j) q_positive
  rw [Rat.intCast_mul,q_cast] at m
  unfold read;grind

theorem positive (p : 0 < i) : 0 < read i := by
  have v := Rat.intCast_lt_intCast.mpr p
  rw [Rat.intCast_zero] at v
  unfold read;grind

theorem lower_div (i : Int) (p : 0 < j) :
    read (roundLo (i*quantum) j)*read j ≤ read i := by
  have t := floored (i*quantum) p
  rw [Rat.intCast_mul,q_cast] at t
  unfold read;grind

theorem upper_div (i : Int) (p : 0 < j) :
    read i ≤ read (roundHi (i*quantum) j)*read j := by
  have t := ceiling (i*quantum) p
  rw [Rat.intCast_mul,q_cast] at t
  unfold read;grind

end OnlineRTSP.Enclose
