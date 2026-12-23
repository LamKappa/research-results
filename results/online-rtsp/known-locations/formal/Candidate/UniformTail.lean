import Candidate.AccruedLoss
import Candidate.PricesCombine
namespace OnlineRTSP.Listing
open Deterministic
variable {R b H r W p h X w q E B S : Rat}

variable {P Y M K a U t k : Rat} {i j : Nat} {flag : Bool}

variable {Z : Rat}

def winner (p h X : Rat) :=
  cheapest (fun i => -guarantee i p h X) 0 [1,2,3,4,5]

def best (p h X : Rat) := guarantee (winner p h X) p h X
def target (R b H r : Rat) := R*best (b/R) (H/R) (r/R)

theorem winner_lt (p h X : Rat) : winner p h X < 6 :=
  List.mem_range.mp (show winner p h X ∈ List.range 6 from cheapest_mem _ 0 [1,2,3,4,5])

theorem benchmark {i : Nat} (lt : i<6) (p h X : Rat) : guarantee i p h X ≤ best p h X := by
  have m : i ∈ [0,1,2,3,4,5] := show i ∈ List.range 6 from List.mem_range.mpr lt
  have u : -best p h X ≤ -guarantee i p h X := cheapest_le (fun j => -guarantee j p h X)
    0 [1,2,3,4,5] m
  grind

theorem target_ge (i : Nat) (lt : i<6) (e : 0<R) (b H r : Rat) :
    commitment i R b H r ≤ target R b H r :=
  Rat.mul_le_mul_of_nonneg_left (benchmark lt _ _ _) (Rat.le_of_lt e)

theorem curve_six (p h X : Rat) : guarantee 6 p h X=p-2*p*(p-h) := by
  simp only [guarantee,loss,flat,row,value,fees,sumOn,List.foldr_nil,sq]
  rw [ite_eq_right (by decide : (6:Nat)≠5)];grind

theorem flat_target (r : Rat) (s : Ratios R b H k W p h X w) :
    commitment 6 R b H r=b-2*p*(b-H) := by
  have a := Rat.div_mul_cancel (a:=b) (Rat.ne_of_gt s.pos)
  have c := Rat.div_mul_cancel (a:=H) (Rat.ne_of_gt s.pos)
  have u : b/R=p := by rw [←s.weight,Rat.mul_div_cancel (Rat.ne_of_gt s.pos)]
  rw [commitment,curve_six,u]
  have v := s.weight
  rw [show R*(p-2*p*(p-H/R))=p*R-2*p*(p*R-H/R*R) by grind,v,c]

theorem uniform_stop (s : Ratios R b H r W p h X w) (joint : H+S ≤ b+Z)
    (nn : 0 ≤ S) (nz : 0 ≤ Z) :
    max (commitment 6 R b H r) H-Z ≤ b-2*p*S := by
  have charged := Rat.mul_le_mul_of_nonneg_left joint s.slack
  have l := Rat.mul_le_mul_of_nonneg_right s.half nz
  have z := Rat.mul_le_mul_of_nonneg_right s.half nn
  rw [flat_target r s];grind

theorem pay_uniform {I : Type} (l : List I) (v c f : I → Rat)
    (s : Ratios R b H r W p h X w) (price : ∀ i ∈ l, 0 ≤ c i)
    (joint : H+sumOn l c ≤ b+Z) (nz : 0 ≤ Z) (size : sumOn l v=R)
    (fee : ∀ i ∈ l, p*v i-2*p*c i ≤ f i) :
    max (commitment 6 R b H r) H-Z ≤ sumOn l f := by
  have res := uniform_stop s joint (Network.nn_sum price) nz
  have fits := sumOn_mono _ fee
  rw [sum_subtract,sum_left_scale,sum_left_scale,size,s.weight] at fits
  exact Rat.le_trans res fits

theorem sufficient_credit (c : Current R b H r W) (now : b ≤ H) :
    target R b H r ≤ H := by
  have s := c.context
  have p : b/R ≤ H/R := by apply Rat.le_of_mul_le_mul_right _ s.pos;rw [s.weight,s.prev];exact now
  have a := paid_when_high (winner (b/R) (H/R) (r/R)) s.slack s.half (Rat.le_of_lt s.left) s.right p
  have lim := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt s.pos)
  rw [s.prev] at lim
  unfold target;rw [Rat.mul_comm];exact lim

end OnlineRTSP.Listing
