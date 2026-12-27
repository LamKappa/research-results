import Candidate.Offline2087.OuterSlices
import Candidate.Offline2087.Perform

namespace Offline2087.Pre
open OnlineRTSP OnlineRTSP.Network Offer Quota
open Tail (t₀ t₁ t₂ a q p)

def width (x : Rat) (j : Nat) :=
  if x≤Offer.Flow.time j then Offer.Flow.lengthOf j else 0

def reserve (m D P : Rat) := 2*(m+1)*D+2*P+4*(3*q+p)*P+42*D

theorem gaps (x : Rat) (nn : 0≤x) :
    max 0 (t₀-max 0 x)+max 0 (a-max Tail.d x)+
      width x 0+width x 1+width x 2 ≤ max 0 (a-x) := by
  have o := Tail.windows
  simp (config:={decide:=true}) only [width,Offer.Flow.time,Offer.Flow.base_windows.1,
    Offer.Flow.base_windows.2.1,Offer.Flow.base_windows.2.2]
  grind

theorem restored {ρ h P : Rat} (ge : 1≤ρ) (fee : ρ*h≤h+2*P) {v : Rat} (hi : v ≤ h) :
    ρ*v≤v+2*P := by
  have := Rat.mul_le_mul_of_nonneg_left hi (show 0≤ρ-1 by grind);grind

theorem window_n {j : Nat} (b : j<3) : 0≤Offer.Flow.lengthOf j := by
  have h : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases h with rfl|rfl|rfl <;> decide +kernel

theorem bonus {D P : Rat} (dn : 0≤D) (pn : 0≤P) (j : Nat) :
    0≤4*(q+Offer.Flow.third j)*P+14*D := by
  have h := Offer.Flow.third_nn j
  have a : 0≤q := by decide +kernel
  have := Rat.mul_nonneg (show 0≤4*(q+Offer.Flow.third j) by grind) pn
  grind

variable {C V : Type} [DecidableEq C] (c : Axis C) (o : C → V)
    (l : List (Orbit.VisitAt V)) (w : Walks V)
def front := l.filter (fun p => Circle.early p.2)
def rear := l.filter (fun p => Circle.rear p.2)
def window (j : Nat) :=
  let i := c.place (Offer.Flow.time j)
  Paint.loopAt i (o i) (Offer.Flow.tourList w j)
def ride : Paint C V :=
  Paint.append (Paint.append (Orbit.rides c o (front l)) (Orbit.rides c o (rear l)))
    (Paint.append (Paint.append (window c o w 0) (window c o w 1)) (window c o w 2))

variable {c o l w}
theorem front_in {v : Orbit.VisitAt V} :
    v ∈ front l ↔ v ∈ l ∧ 0≤v.2 ∧ v.2<t₀ := by
  simp only [front,List.mem_filter,Circle.early,decide_eq_true_eq]

theorem rear_in {v : Orbit.VisitAt V} :
    v ∈ rear l ↔ v ∈ l ∧ Tail.d≤v.2 ∧ v.2<a := by
  simp only [rear,List.mem_filter,Circle.rear,decide_eq_true_eq]

theorem window_fee {D P : Rat} {d : Space V} (c₀ : c.Good) (dn : 0≤D) (pn : 0≤P)
    {j : Nat} (b : j<3) (cost : via d (o (c.place (Offer.Flow.time j))) (o (c.place (Offer.Flow.time j)))
      (Offer.Flow.tourList w j) ≤ Offer.Flow.due D P j)
    (i : C) :
    Paint.bill c d (window c o w j) i ≤
      width (c.left i) j+4*(q+Offer.Flow.third j)*P+14*D := by
  have t : 0≤Offer.Flow.time j := by
    have y : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases y with rfl|rfl|rfl <;> decide +kernel
  unfold window;rw [Paint.time_fee _ c₀]
  have q := window_n b
  have k := bonus dn pn j
  split
  · next h =>
    rw [width,ite_eq_left (c₀.start t h)]
    exact cost
  · unfold width;split <;> grind

theorem fee {D P h ρ : Rat} {d : Space V} (c₀ : c.Good)
    (dia : Diameter d D) (pn : 0≤P) (big : 36/25<h) (ge : 1≤ρ)
    (rate : ρ*h≤h+2*P)
    (sorted : Orbit.lined d ρ l)
    (walks : ∀ j<3, via d (o (c.place (Offer.Flow.time j))) (o (c.place (Offer.Flow.time j)))
      (Offer.Flow.tourList w j) ≤ Offer.Flow.due D P j) (i : C) :
    Paint.bill c d (ride c o l w) i ≤ max 0 (a-c.left i)+reserve c.labels.length D P := by
  have dn := dia (o i) (o i);rw [d.diag] at dn
  have x := c₀.unit i
  have u := gaps (c.left i) x.1
  have fr := Orbit.outer_slices (l:=front l) (r:=rear l) dia (show 0<ρ by grind)
    (List.Pairwise.filter _ sorted) (List.Pairwise.filter _ sorted) o c₀ i
    (b:=t₀) (u:=Tail.d) (v:=a) (by decide +kernel) (by decide +kernel)
    (fun _ k => ⟨(front_in.mp k).2.1,Rat.le_of_lt (front_in.mp k).2.2⟩)
    (fun _ k => ⟨(rear_in.mp k).2.1,Rat.le_of_lt (rear_in.mp k).2.2⟩)
  have z₀ := window_fee c₀ dn pn (j:=0) (by decide) (walks 0 (by decide)) i
  have z₁ := window_fee c₀ dn pn (j:=1) (by decide) (walks 1 (by decide)) i
  have z₂ := window_fee c₀ dn pn (j:=2) (by decide) (walks 2 (by decide)) i
  have a₁ : a≤36/25 := by decide +kernel
  have n₀ := window_n (j:=0) (by decide)
  have n₁ := window_n (j:=1) (by decide)
  have n₂ := window_n (j:=2) (by decide)
  have nonneg (j : Nat) (g : 0≤Offer.Flow.lengthOf j) : 0≤width (c.left i) j := by
    unfold width;split <;> grind
  have n := nonneg _ n₀;have e := nonneg _ n₁;have d' := nonneg _ n₂
  have y := restored ge rate (v:=max 0 (t₀-max 0 (c.left i))+
    max 0 (a-max Tail.d (c.left i))) (by grind)
  simp (config:={decide:=true}) only [Offer.Flow.third] at z₀ z₁ z₂
  simp only [ride,Paint.append_bill,reserve]
  grind
end Offline2087.Pre
