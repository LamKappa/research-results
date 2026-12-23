import Candidate.PriceMenu
namespace OnlineRTSP.Listing
open Deterministic

def cornerCodes : List Code :=
  [⟨1,0,0,0,0,false⟩,settles,⟨5,0,0,0,0,true⟩,⟨5,10000,0,0,0,true⟩]

def Corner (p X : Rat) := 999/2000 ≤ p ∧ p ≤ 1/2 ∧ 0<X ∧ X ≤ 1/1024

def rightQuadratic : Poly2 :=
  ⟨3045727/2000000,24689101/100000000,-6850118867/100000000000⟩

theorem right_piece {p : Rat} (lo : 499/1000 ≤ p) (hi : p ≤ 1/2) :
    flat (row 0) p=value rightQuadratic p := by
  have u : (400/1000,1/2) ∈ cuts := by decide +kernel
  have e : flat (row 0) p=value (atPoint (row 0) (400/1000)) p :=
    atPoint_eq (v:=1/2) (on_piece 0 u).1 (by grind) hi
  rw [e]
  unfold value
  have a : (atPoint (row 0) (400/1000)).k=rightQuadratic.k := by decide +kernel
  have b : (atPoint (row 0) (400/1000)).b=rightQuadratic.b := by decide +kernel
  have c : (atPoint (row 0) (400/1000)).c=rightQuadratic.c := by decide +kernel
  rw [a,b,c]

theorem right_change {a b : Rat} (lo : 499/1000 ≤ a) (order : a ≤ b) (hi : b ≤ 1/2) :
    176/100*(b-a) ≤ flat (row 0) b-flat (row 0) a ∧
    flat (row 0) b-flat (row 0) a ≤ 177/100*(b-a) := by
  rw [right_piece (Rat.le_trans lo order) hi,right_piece lo (Rat.le_trans order hi)]
  have rate := show 176/100 ≤ rightQuadratic.k*(b+a)+rightQuadratic.b ∧
      rightQuadratic.k*(b+a)+rightQuadratic.b ≤ 177/100 by
    simp only [rightQuadratic];grind
  have pos : 0 ≤ b-a := by grind
  have := Rat.mul_le_mul_of_nonneg_right rate.1 pos
  have := Rat.mul_le_mul_of_nonneg_right rate.2 pos
  unfold value;grind

theorem right_high {a : Rat} (lo : 499/1000 ≤ a) (hi : a ≤ 1/2) :
    433/1000 ≤ flat (row 0) a := by
  have g := (right_change Rat.le_refl lo hi).1
  have q : (433:Rat)/1000 ≤ flat (row 0) (499/1000) := by decide +kernel
  grind

theorem zero_price : (row 0).price=122/100 := by decide +kernel

theorem normal_zero (p h X : Rat) :
    guarantee 0 p h X=p-flat (row 0) p+122/100*p*h := by
  rw [guarantee,zero_price,loss,ite_eq_right (by decide : (0:Nat)≠5)];grind

variable {R b H r W p h X w q E B S : Rat}

variable {P Y M K a U t k : Rat} {i j : Nat} {flag : Bool}


theorem corner_near (s : Corner p X) (small : h ≤ 13/100) :
    guarantee 0 p h X < askWait 0 p h X false := by
  obtain ⟨l,u,_,_⟩ := s
  have t := right_high (a:=p) (by grind) u
  have v := Rat.mul_le_mul_of_nonneg_left small (show 0 ≤ p by grind)
  have n : (147:Rat)/1000 < pivot-flat (row 0) pivot := by decide +kernel
  rw [normal_zero,askWait,normal_zero,ite_eq_right (by decide)]
  grind

theorem corner_rich (s : Corner p X) (large : 18/100 ≤ h) : guarantee 0 p h X < h := by
  obtain ⟨l,u,_,_⟩ := s
  have t := right_high (a:=p) (by grind) u
  have v := Rat.mul_le_mul_of_nonneg_right u (show 0 ≤ h by grind)
  rw [normal_zero];grind

end OnlineRTSP.Listing
