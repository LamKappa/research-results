import Candidate.PostValue
namespace OnlineRTSP.Enclose
open Listing Deterministic

def lowerCheck (c : Code) (t : Tile) :=
  decide ((alpha c).val.hi≤(wage c t).val.lo) ||
   (decide (c.j≠7 ∧ c.tag≠6 ∧ (alpha c).val.lo+(alpha c).val.lo ≤ (facet c.j).price) &&
      boxTest t c (facet c.j).price (-(alpha c).val.lo))

variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}

theorem slope_cut {m B Y : Rat} (pos : 0<Y) (full : a*Y≤m*B)
    (limit : a+a ≤ m) : a ≤ m*(delayed B Y/Y) := by
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt pos),delayed,Rat.min_def]
  split
  · exact full
  · have := Rat.mul_le_mul_of_nonneg_right limit (Rat.le_of_lt pos)
    grind

theorem wage_floor (k : Within t p X) (d : Post c t p X) (ok : lowerCheck c t=true) :
    c.a ≤ c.M p X := by
  simp only [lowerCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with a|⟨⟨j,tag,l⟩,r⟩
  · exact (installment ..).order d.wages a
  have e := on_box k r
  rw [mix,budget_eq tag,coef_val,read_neg,alpha_val] at e
  have b := read_mono.mpr l
  rw [read_plus,alpha_val,coef_val] at b
  have pos := k.markY.pos (d.positive j tag)
  simp only [Code.M,slopeOf,ite_eq_right j,Code.tail,ite_eq_right (Rat.ne_of_gt pos)]
  exact slope_cut pos (by grind) b

theorem chain_zero : c.a=0 ↔ c.chain=0 := by
  by_cases h : c.chain=0
  · rw [Code.a,h];decide +kernel
  · have u := Rat.natCast_pos.mpr (show 0<c.chain by omega)
    rw [Code.a];grind

theorem min_positive (c : Code) : 0 ≤ c.a ∧ 0 ≤ c.omega := by
  have s : 0 ≤ (c.chain:Rat) := Rat.natCast_nonneg
  have t : 0 ≤ (c.theta:Rat) := Rat.natCast_nonneg
  unfold Code.a Code.omega;grind

end OnlineRTSP.Enclose
