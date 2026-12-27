import Candidate.CoefficientWidth
import Candidate.ScaleCapacity
namespace Offline2087
open OnlineRTSP OnlineRTSP.Network

/-- A fixed common denominator, even for previously generated rows.
This property is used to bound the cost of iterative splitting. -/
def IntegralAt (d : Nat) (x : Rat) := ∃ z : Int, (d:Rat)*x=(z:Rat)

namespace IntegralAt
variable {d e : Nat} {u v : Rat}

theorem zero (d : Nat) : IntegralAt d 0 := ⟨0,by rw [Rat.mul_zero,Rat.intCast_zero]⟩
theorem one (d : Nat) : IntegralAt d 1 :=
  ⟨d,by rw [Rat.mul_one,Rat.intCast_natCast]⟩
theorem add (a : IntegralAt d u) (b : IntegralAt d v) : IntegralAt d (u+v) := by
  obtain ⟨z,p⟩ := a;obtain ⟨w,q⟩ := b
  exact ⟨z+w,by rw [Rat.mul_add,p,q,Rat.intCast_add]⟩
theorem neg (a : IntegralAt d u) : IntegralAt d (-u) := by
  obtain ⟨z,p⟩ := a
  exact ⟨-z,by rw [Rat.intCast_neg,←p];grind⟩
theorem sub (a : IntegralAt d u) (b : IntegralAt d v) : IntegralAt d (u-v) := by
  rw [Rat.sub_eq_add_neg];exact a.add b.neg
theorem min (a : IntegralAt d u) (b : IntegralAt d v) : IntegralAt d (Min.min u v) := by
  rw [Rat.min_def];split <;> assumption
theorem max (a : IntegralAt d u) (b : IntegralAt d v) : IntegralAt d (Max.max u v) := by
  rw [Rat.max_def];split <;> assumption
theorem mul (a : IntegralAt d u) (b : IntegralAt e v) : IntegralAt (d*e) (u*v) := by
  obtain ⟨z,p⟩ := a;obtain ⟨w,q⟩ := b
  exact ⟨z*w,by rw [Rat.natCast_mul,Rat.intCast_mul,←p,←q];grind⟩
theorem extend (a : IntegralAt d u) (e : Nat) : IntegralAt (d*e) u :=
  by have h := a.mul (one e);rwa [Rat.mul_one] at h

theorem sum {A : Type} {l : List A} {f : A → Rat} (h : ∀ a ∈ l, IntegralAt d (f a)) :
    IntegralAt d (sumOn l f) := by
  induction l with
  | nil => exact zero d
  | cons a l ih => exact (h _ (.head _)).add (ih fun _ m => h _ (.tail _ m))

theorem common {A : Type} (l : List A) (f : A → Rat) {a : A} (h : a ∈ l) :
    IntegralAt (Flow.common f l) (f a) := Flow.scaled_entry f h

theorem size (a : IntegralAt d u) (pd : 0<d) (p : 0≤u) (q : u≤v) :
    width u ≤ width v+2*digits d := by
  obtain ⟨z,e⟩ := a
  have m : Polytope.mag (z:Rat) ≤ d*v := by
    have k := Rat.mul_nonneg (Rat.natCast_nonneg (a:=d)) p
    have l := Rat.mul_le_mul_of_nonneg_left q (Rat.natCast_nonneg (a:=d))
    rw [←e];unfold Polytope.mag;grind
  have k := Polytope.integer_width m
  have h : width ((d:Rat)*v) ≤ digits d+width v :=
    by have t := width_mul (d:Rat) v;rwa [Polytope.width_nat] at t
  have pos := Rat.natCast_pos.mpr pd
  have t : u=(z:Rat)/(d:Rat) := by
    rw [←e,Rat.mul_comm,Rat.mul_div_cancel (Rat.ne_of_gt pos)]
  rw [t]
  have r := width_div (z:Rat) (d:Rat)
  rw [Polytope.width_nat] at r;omega

end IntegralAt
end Offline2087
