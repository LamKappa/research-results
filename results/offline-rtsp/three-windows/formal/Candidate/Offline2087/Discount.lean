import Candidate.Offline2087.Both

/-! §5.2: one common signed scale, including a separate treatment
of outer-arc representatives of band 3. -/
namespace Offline2087.Offer
open OnlineRTSP Payment Price
open Tail (t₀ a d low high)

def last (h : Rat) := 1-(a-d)/h
def fraction (h : Rat) := last h/high
def basic (_i : Nat) (h σ : Rat) :=
  1-(max (t₀-σ) 0 + max (a-max d σ) 0)/h
def weight (i : Nat) (h σ : Rat) := if i=3 then last h else basic i h σ
def mode (i : Nat) (v : Rat) := if i=0 ∧ v<0 then 0 else 1

structure Phase (i : Nat) (h σ : Rat) : Prop where
  big : 36/25 < h
  small : h ≤ 3/2
  left : 0 ≤ σ
  zero : i=0 → σ ≤ t₀
  middle : i=1 ∨ i=2 → t₀ ≤ σ ∧ σ ≤ d
  lastBand : i=3 → t₀ ≤ σ

namespace Phase
variable {i : Nat} {h σ : Rat}

theorem rate (p : Phase i h σ) : 0 < fraction h ∧ fraction h ≤ 1 ∧
    fraction h*high=last h := by
  have n : 0<high := by decide +kernel
  obtain ⟨_,k,t⟩ := Tail.phase h p.big p.small
  change last h ≤ high at k
  change 0 < last h at t
  have eq : fraction h * high = last h := Rat.div_mul_cancel (Rat.ne_of_gt n)
  exact ⟨(Rat.mul_lt_mul_right n).mp (by rw [eq,Rat.zero_mul];exact t),
    Rat.le_of_mul_le_mul_right (by rw [eq,Rat.one_mul];exact k) n,eq⟩

theorem basic_bounds (p : Phase i h σ) :
    low ≤ basic i h σ ∧ basic i h σ ≤ 1 := by
  have s := (Tail.phase h p.big p.small).1
  have z := p.left
  have hp : 0 < h := by have := p.big;grind
  have t : 0<t₀ := by decide +kernel
  have l : d<a := by decide +kernel
  let m := max (t₀-σ) 0 + max (a-max d σ) 0
  have u : 0 ≤ m ∧ m ≤ a-d+t₀ := by unfold m;grind
  have v : m/h ≤ (a-d+t₀)/h := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp),Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    exact u.2
  have r : 0 ≤ m/h := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    exact u.1
  have h₀ (x y : Rat) (z : x ≤ y) : 1-y ≤ 1-x := by grind
  have h₁ (x : Rat) (z : 0 ≤ x) : 1-x ≤ 1 := by grind
  exact ⟨Rat.le_trans s (h₀ _ _ v),h₁ _ r⟩

theorem middle_rate (p : Phase i h σ) (nz : i ≠ 0) (hi : i ≤ 3) :
    weight i h σ = last h := by
  unfold weight
  split
  · rfl
  · next t =>
    obtain ⟨m,n⟩ := p.middle (by omega)
    have k : d < a := by decide +kernel
    unfold basic last
    rw [show max (t₀-σ) 0 + max (a-max d σ) 0 = a-d by grind]

theorem early_rate (p : Phase i h σ) (z : i=0) :
    fraction h*low ≤ weight i h σ ∧ weight i h σ ≤ last h := by
  have w := p.basic_bounds.1
  have u := Rat.mul_le_mul_of_nonneg_right p.rate.2.1 (show 0 ≤ low by decide +kernel)
  have s := p.zero z
  have v : t₀ ≤ d := by decide +kernel
  have g : d ≤ a := by decide +kernel
  have hp : 0 < h := by have := p.big;grind
  rw [weight,ite_eq_right (by omega)]
  refine ⟨by grind,?_⟩
  unfold basic last
  have le (x y : Rat) (e : x ≤ y) : 1-y/h ≤ 1-x/h := by
    have f : x/h ≤ y/h := by
      apply Rat.le_of_mul_le_mul_right _ hp
      rw [Rat.div_mul_cancel (Rat.ne_of_gt hp),Rat.div_mul_cancel (Rat.ne_of_gt hp)]
      exact e
    grind
  exact le _ _ (by grind)

theorem weight_nn (p : Phase i h σ) : 0 ≤ weight i h σ := by
  have b := p.basic_bounds.1
  have u := (Tail.phase h p.big p.small).2.2
  have v : 0 < low := by decide +kernel
  unfold weight
  split
  · exact Rat.le_of_lt u
  · exact Rat.le_trans (Rat.le_of_lt v) b

theorem signed (p : Phase i h σ) (hi : i≤3) (z : Rat) :
    weight i h σ*z ≤ fraction h*(discount i (mode i z)*z) := by
  have e := p.rate.2.2
  by_cases k : i=0
  · obtain ⟨lo,u⟩ := p.early_rate k
    by_cases neg : z<0
    · have a : discount i (mode i z)=low := by
        rw [k,mode,ite_eq_left ⟨rfl,neg⟩];decide +kernel
      have m := Rat.mul_le_mul_of_nonneg_right lo (show 0 ≤ -z by grind)
      rw [a];grind
    · have a : discount i (mode i z)=high := by
        rw [k,mode,ite_eq_right (by grind)];decide +kernel
      rw [a,← Rat.mul_assoc,e]
      exact Rat.mul_le_mul_of_nonneg_right u (by grind)
  · have a : discount i (mode i z)=high := by
      unfold discount priceFactor
      rw [ite_eq_right (by grind)]
      decide +kernel
    rw [a,← Rat.mul_assoc,e,p.middle_rate k hi];exact Rat.le_refl

end Phase

namespace Arc
variable {x y : Arc}

theorem Valid.removed (k : x.Valid) (j : x.band=3) : x.minimum ≤ x.gross := by
  have u (i : Nat) (hi : i < 3) : 0 ≤ x.deltaAt i := by
    have t : i < x.band := by rw [j];exact hi
    rw [deltaAt,ite_eq_left t]
    exact (delta_range _ (k.bounded i hi) (k.mean i hi t)).1
  have a := u 0 (by decide);have b := u 1 (by decide);have c := u 2 (by decide)
  have l : x.late ≤ 1 := late_cap x.band x.X x.Y
  have m := Rat.mul_le_mul_of_nonneg_left l k.nn
  have p := Rat.mul_nonneg (show 0 ≤ Tail.g by decide +kernel) (show 0 ≤ sum3 x.deltaAt by
    unfold sum3;grind)
  unfold minimum gross deltaFee
  grind

def top (x : Arc) (h σ : Rat) := basic x.band h σ*x.gross + weight x.band h σ*x.excess
def scalar (x y : Arc) := quote x.band x.first y.first (values x.X) (values x.Y)
def priced (x y : Arc) := discount x.band (mode x.band (x.scalar y))*x.scalar y

theorem Opposite.cap (t : x.Opposite y) :
    Tax.capped x.band x.X x.Y (x.priced y) :=
  ⟨x.first,t.left.start,y.first,by rw [←t.label];exact t.right.start,_,Rat.le_refl⟩

theorem Opposite.estimate (t : x.Opposite y) {h σ : Rat} (p : Phase x.band h σ) :
    x.top h σ+y.top h σ ≤ 2*x.cost*(basic x.band h σ+fraction h*x.priced y) := by
  have b := congrArg (fun r => basic x.band h σ*r) t.gross
  have e : x.excess+y.excess ≤ 2*x.cost*x.scalar y := t.directed
  have f := Rat.mul_le_mul_of_nonneg_left e p.weight_nn
  have m := Rat.mul_le_mul_of_nonneg_left (p.signed t.left.range (x.scalar y))
    (show 0 ≤ 2*x.cost by have := t.left.nn;grind)
  unfold top priced
  rw [t.label];grind
end Arc
end Offline2087.Offer
