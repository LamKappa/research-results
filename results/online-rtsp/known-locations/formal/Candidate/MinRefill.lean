import Candidate.SegmentShare
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}


theorem fee_dom {b W : Rat} (k : Bool) (nn : 0 ≤ q) (le : b ≤ W) :
    adjustment k (q*b) W ≤ factor k q*W := by
  have := Rat.mul_le_mul_of_nonneg_left le nn
  cases k <;> simp only [adjustment,factor,Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem nonneg_price (u : Rest o pool live left) (d : Space V) : 0 ≤ Price.mu pool live d :=
  Price.nonnegative u.full u.unique d

theorem avg_residual (u : Rest o pool live left) (pos : 0 < via d o o left)
    (nn : 0 ≤ q) (lim : q ≤ 1) (kind : Bool) (root : o ∈ vs) (all : left ⊆ vs) :
    via d o o (choose d kind o pool live left q).2 ≤
      (1-q)*via d o o left+factor kind q*Price.mu pool live d+2*Geo.diameter d vs := by
  let R := via d o o left
  let W := Price.mu pool live d
  let add := (1-q)*R+2*Geo.diameter d vs
  obtain ⟨g,z,b⟩ := witness_tree d u.full u.distinct u.unique u.center
  have mean := (Circle.const_mean _ _ add).add (at_cost u z pos nn lim kind)
  have v : via d o o (choose d kind o pool live left q).2 ≤
      add+adjustment kind (q*sumOn g (fare d)) W := by
    apply mean.lower pos
    intro a m
    have split0 := cutAt pos nn lim m
    have p := (retained u z split0 d kind).2
    have t := Rat.mul_le_mul_of_nonneg_left lim (Rat.le_of_lt pos)
    rw [Rat.mul_one] at t
    have bound : via d o o (backward d o left q a) ≤ add := by
      have h := Circle.bound root all (a+R*q) (d:=d) (h:=R-R*q) (by unfold R;grind)
      refine Rat.le_trans h ?_
      unfold add;grind
    have k := Geo.least_le (fun j => via d o o (sample d kind o pool live left q j).2) R m
    exact Rat.le_trans k (Rat.le_trans p (Rat.add_le_add_right.mpr bound))
  refine Rat.le_trans v ?_
  have := fee_dom kind nn b
  unfold add W R;grind

structure Split (d : Space V) (o : V) (pool vs live left : List V)
    (kind : Bool) (q : Rat) (z : List V × List V) : Prop where
  order : (z.1++z.2).Perm left
  early : ∀ x ∈ z.1, x ∉ live
  cost : via d o o z.1 ≤ via d o o left*q+2*Geo.diameter d vs
  reserve : via d o o z.2 ≤
    (1-q)*via d o o left+factor kind q*Price.mu pool live d+2*Geo.diameter d vs

theorem minimize (u : Rest o pool live left) (pos : 0 < via d o o left)
    (nn : 0 ≤ q) (lim : q ≤ 1) (kind : Bool) (root : o ∈ vs) (all : left ⊆ vs) :
    Split d o pool vs live left kind q (choose d kind o pool live left q) := by
  let z := pick d kind o pool live left q
  have m : z ∈ options d o left q := Geo.least_mem _ _ rfl
  have cut := cutAt pos nn lim m
  obtain ⟨g,h,_⟩ := witness_tree d u.full u.distinct u.unique u.center
  have perm := (retained u h cut d kind).1
  refine ⟨perm,fun _ m => (aboard_iff.mp m).2,?_,avg_residual u pos nn lim kind root all⟩
  have short : (aboard live (forward d o left q z)).Sublist (forward d o left q z) := List.filter_sublist
  exact Rat.le_trans (via_subsequence d o o short) (Circle.bound root all z
    (Rat.mul_nonneg (Rat.le_of_lt pos) nn))

end OnlineRTSP.Refill
