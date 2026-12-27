import Candidate.Offline2087.Supply
import Candidate.Offline2087.Rewards
import Candidate.Offline2087.PriceSum

/-! A quote for an occurrence with an actual child, and one common
post-deletion matching. φ and δ already include the length of the link. -/
namespace Offline2087.Offer
open OnlineRTSP OnlineRTSP.Network Payment Price
open Tail (g)

structure Arc where
  cost : Rat
  X : Column
  Y : Column
  band : Nat
  first : Nat
  minor : Vector3
  law : Nat → Law
  diff : Nat → Sample

namespace Arc
variable (x : Arc)
def height (j : Nat) := xy (values x.X) (values x.Y) j
def fuel (j : Nat) (u : Rat) := delta (x.law j) x.cost (x.diff j) u
def phi (j : Nat) := if j<x.band then (x.law j).mean (x.diff j) else 0
def depth (j : Nat) := if j<x.band then x.minor j else 0
def deltaAt (j : Nat) := if j<x.band then x.fuel j (x.minor j) else 0
def shift := g*sum3 x.phi
def depthFee := 2*g*sum3 x.depth
def deltaFee := g*sum3 x.deltaAt
def gross := x.cost + x.shift
def early := B x.band (values x.X) (values x.Y)
def late := C x.band (values x.X) (values x.Y)
def prize := x.cost * (1+x.early-x.late+x.depthFee)
def minimum := x.cost*x.late+x.shift-x.deltaFee
def value (R : Rat) := x.minimum + R*x.prize
def misses := residual x.first (values x.X)
def excess := x.value x.misses - x.gross

/-- The post-matching charge at an individual window, in units *before*
multiplication by the common rate g. -/
def charge (j : Nat) (keep : Bool) :=
  if j<x.band then
    (x.law j).mean (x.diff j)-x.fuel j (x.minor j)+
      (if keep then 2*x.minor j else x.height j)*x.cost
  else if keep then x.height j*x.cost else 0

structure Valid : Prop where
  nn : 0 ≤ x.cost
  order : ordered x.X ∧ ordered x.Y
  range : x.band ≤ 3
  start : x.first ≤ x.band
  minor_ok : ∀ j < 3, j<x.band →
    0 ≤ x.minor j ∧ x.minor j ≤ values x.X j ∧ (j<x.first → x.minor j=0)
  bounded : ∀ j < 3, ∀ s, -x.cost ≤ x.diff j s ∧ x.diff j s ≤ x.cost
  mean : ∀ j < 3, j<x.band → (x.law j).mean (toss (x.minor j)) = x.minor j
  cap : ∀ j < 3, j<x.band →
    x.fuel j (x.height j) = x.height j*x.cost+(x.law j).mean (x.diff j)

theorem single_charge (j : Nat) (keep : Bool) :
    g * x.charge j keep =
      x.cost*latePiece x.band j (values x.X) (values x.Y) + g*x.phi j - g*x.deltaAt j +
        (if keep then x.cost*(earlyPiece x.band j (values x.X) (values x.Y) -
          latePiece x.band j (values x.X) (values x.Y)+2*g*x.depth j) else 0) := by
  unfold charge latePiece phi deltaAt depth earlyPiece height
  by_cases h : j<x.band <;> cases keep <;> grind

theorem recombine (keep : Bool) :
    (if keep then x.cost else 0) + g*sum3 (fun j => x.charge j keep) =
      x.minimum + (if keep then x.prize else 0) := by
  have a := x.single_charge 0 keep
  have b := x.single_charge 1 keep
  have c := x.single_charge 2 keep
  simp only [minimum,prize,early,late,B,C,shift,deltaFee,depthFee,sum3]
  cases keep <;> grind

variable {x}

theorem Valid.pos_depth (h : x.Valid) (j : Nat) (hj : j < 3) : 0 ≤ x.depth j := by
  unfold depth;split
  · exact (h.minor_ok _ hj ‹_›).1
  · exact Rat.le_refl

theorem Valid.good_prize (h : x.Valid) : 0 ≤ x.prize := by
  have steps (j : Nat) (hj : j < 3) :
      0 ≤ earlyPiece x.band j (values x.X) (values x.Y)+2*g*x.depth j := by
    have a := h.pos_depth j hj
    have b := (value_unit x.X j).1
    unfold earlyPiece Tail.g xy
    grind
  have s₀ := steps 0 (by decide)
  have s₁ := steps 1 (by decide)
  have s₂ := steps 2 (by decide)
  have z : x.late ≤ 1 := late_cap x.band x.X x.Y
  apply Rat.mul_nonneg h.nn
  unfold early B depthFee sum3;unfold Tail.g at *
  grind

theorem Valid.nonneg (h : x.Valid) : 0 ≤ x.minimum := by
  have slice (j : Nat) (hj : j < 3) :
      g*x.deltaAt j ≤ x.cost*latePiece x.band j (values x.X) (values x.Y)+g*x.phi j := by
    unfold deltaAt latePiece phi
    split
    · next late =>
      have m : x.minor j ≤ x.height j := by
        have := (h.minor_ok j hj late).2.1
        unfold height xy;grind
      have z : x.fuel j (x.minor j) ≤ x.fuel j (x.height j) :=
        delta_mono _ (fun s => (h.bounded j hj s).1) m
      rw [h.cap j hj late] at z
      have s := Rat.mul_le_mul_of_nonneg_left z (show 0 ≤ g by decide +kernel)
      unfold height at s;grind
    · grind
  have a := slice 0 (by decide)
  have b := slice 1 (by decide)
  have c := slice 2 (by decide)
  simp only [minimum,late,C,shift,deltaFee,sum3];grind

theorem Valid.value_safe (h : x.Valid) {R : Rat} (l : 0 ≤ R) (b : R ≤ x.misses) :
    0 ≤ x.value R ∧ x.value R ≤ x.value x.misses := by
  have p := Rat.mul_nonneg l h.good_prize
  have m := Rat.mul_le_mul_of_nonneg_right b h.good_prize
  have z := h.nonneg
  unfold value;grind

theorem Valid.base (h : x.Valid) : 0 ≤ x.gross := by
  have low (j : Nat) (hj : j < 3) : -x.cost ≤ x.phi j := by
    unfold phi;split
    · exact (x.law j).lo (fun s => (h.bounded _ hj s).1)
    · have := h.nn;grind
  have a := low 0 (by decide)
  have b := low 1 (by decide)
  have c := low 2 (by decide)
  have nn := h.nn
  unfold gross shift sum3 Tail.g;grind

end Arc
end Offline2087.Offer
