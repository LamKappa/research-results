import Candidate.Offline2087.Offer

/-! Equation (5). The two oriented bills may use different descendant
subtrees and cut-in windows. They do share endpoints, nominal timestamp,
and the measure used for potential differences. -/
namespace Offline2087.Offer
open OnlineRTSP OnlineRTSP.Network Payment Price
open Tail (g)

namespace Arc
variable {x y : Arc}

structure Opposite (x y : Arc) : Prop where
  left : x.Valid
  right : y.Valid
  edge : y.cost = x.cost
  label : y.band = x.band
  one : y.X=x.Y
  two : y.Y=x.X
  law : y.law=x.law
  sign : ∀ j < 3, ∀ s, y.diff j s = -x.diff j s

theorem Opposite.height_eq (h : x.Opposite y) (j : Nat) : y.height j=x.height j := by
  rw [height,height,h.one,h.two];unfold xy;grind

theorem Opposite.tolls (h : x.Opposite y) : y.early=x.early ∧ y.late=x.late := by
  have z : xy (values x.Y) (values x.X)=xy (values x.X) (values x.Y) := by
    funext j;unfold xy;grind
  simp only [early,late,B,C,earlyPiece,latePiece,h.one,h.two,h.label,z,true_and]

theorem Opposite.gross (h : x.Opposite y) : x.gross+y.gross = 2*x.cost := by
  have neg (j : Nat) (hj : j<3) : y.phi j = -x.phi j := by
    rw [phi,phi,h.label,h.law]
    have k : y.diff j = (fun s => (-1)*x.diff j s) := by
      funext s;rw [h.sign j hj];grind
    rw [k,(x.law j).scale]
    split <;> grind
  have s₀ := neg 0 (by decide)
  have s₁ := neg 1 (by decide)
  have s₂ := neg 2 (by decide)
  rw [Arc.gross,Arc.gross,h.edge,shift,shift,sum3,sum3,s₀,s₁,s₂];grind

theorem Valid.hit_bound (h : x.Valid) (j : Nat) (hj : j<3) :
    x.misses*x.depth j ≤ x.depth j ∧
    x.misses*x.depth j ≤ award x.band x.first j (values x.X) := by
  have unit : 0 ≤ x.misses ∧ x.misses ≤ 1 := residual_unit x.X x.first
  have a := Rat.mul_le_mul_of_nonneg_right unit.2 (h.pos_depth j hj)
  rw [Rat.one_mul] at a
  refine ⟨a,?_⟩
  change _ ≤ (if j<x.band ∧ x.first≤j then x.misses*values x.X j else 0)
  unfold depth
  by_cases t : j < x.band
  · obtain ⟨_,l,g⟩ := h.minor_ok j hj t
    by_cases q : x.first ≤ j
    · rw [ite_eq_left t,ite_eq_left ⟨t,q⟩]
      exact Rat.mul_le_mul_of_nonneg_left l unit.1
    · rw [ite_eq_left t,g (by omega),Rat.mul_zero,ite_eq_right (by grind)]
      exact Rat.le_refl
  · rw [ite_eq_right t,ite_eq_right (by grind),Rat.mul_zero];exact Rat.le_refl

theorem Opposite.depth_cost (h : x.Opposite y) (j : Nat) (hj : j<3) :
    2*min (x.depth j) (y.depth j)*x.cost ≤ x.deltaAt j + y.deltaAt j := by
  have s : y.diff j = fun z => -x.diff j z := funext (h.sign j hj)
  by_cases t : j < x.band
  · have q : j < y.band := by rw [h.label];exact t
    have b := h.right.mean j hj q
    rw [h.law] at b
    have z := delta_pair (x.law j) (h.left.bounded j hj) (h.left.mean j hj t) b
    simp only [depth,deltaAt,fuel,ite_eq_left t,ite_eq_left q,h.edge,h.law,s]
    exact z
  · have q : ¬ j < y.band := by rw [h.label];exact t
    simp only [depth,deltaAt,ite_eq_right t,ite_eq_right q];rw [show min (0:Rat) 0=0 by decide +kernel];grind

def bothHit (x y : Arc) (j : Nat) :=
  max (award x.band x.first j (values x.X)) (award x.band y.first j (values x.Y))

theorem Opposite.hit (h : x.Opposite y) (j : Nat) (hj : j<3) :
    2*x.cost*(x.misses*x.depth j + y.misses*y.depth j) -
      (x.deltaAt j+y.deltaAt j) ≤ 2*x.cost*bothHit x y j := by
  obtain ⟨p,q⟩ := h.left.hit_bound j hj
  obtain ⟨u,v⟩ := h.right.hit_bound j hj
  rw [h.label,h.one] at v
  have l := h.depth_cost j hj
  have d : x.misses*x.depth j+y.misses*y.depth j-min (x.depth j) (y.depth j) ≤
      bothHit x y j := by unfold bothHit;grind
  have a := Rat.mul_le_mul_of_nonneg_left d h.left.nn
  grind

theorem Opposite.directed (h : x.Opposite y) :
    x.excess+y.excess ≤ 2*x.cost*quote x.band x.first y.first (values x.X) (values x.Y) := by
  have z (j : Nat) (hj : j<3) := Rat.mul_le_mul_of_nonneg_left (h.hit j hj)
    (show 0 ≤ g by decide +kernel)
  have a := z 0 (by decide)
  have b := z 1 (by decide)
  have c := z 2 (by decide)
  have m : quote x.band x.first y.first (values x.X) (values x.Y) =
      x.early + g*sum3 (bothHit x y) - (1+x.early-x.late)*(2-x.misses-y.misses)/2 := by
    unfold misses
    rw [h.one];rfl
  rw [m,excess,excess,value,value,minimum,minimum,prize,prize,Arc.gross,Arc.gross,
    h.edge,h.tolls.1,h.tolls.2]
  unfold depthFee deltaFee sum3
  grind

end Arc
end Offline2087.Offer
