import Candidate.BackboneExtent
namespace OnlineRTSP.Deterministic
open Geo

variable {q B x e C A R I Y u v z s cut start eta rate y : Rat}

def tollPart (q u v z : Rat) :=
  (1-3/2*q)*v+z-u/2

theorem first_relax (_nn : 0 ≤ q) (hi : q ≤ 1/5) (pos : 0 ≤ C)
    (early : I ≤ 1+delta C x-e+4*tau*C)
    (late : q*Y ≤ q*(1+x+delta C x-start-cut+8*tau*C))
    (all : A+R+q*u/2 ≤ (1-q)*I+q*Y+1/2+6*tau*C+q*v)
    (departure : start=1-B-s-3/2*q*(1-v)) (saved : z=s-cut) :
    A+q*(1-B-x-3/2*q)-delta C x+(1-q)*e-q*tollPart q u v z-errorLimit C ≤ 3/2-R := by
  have b := Rat.mul_le_mul_of_nonneg_left early (by grind : 0 ≤ 1-q)
  have t0 := Rat.mul_nonneg (Rat.le_of_lt tau_pos) pos
  have h := Rat.mul_le_mul_of_nonneg_right hi t0
  have p := Rat.mul_nonneg (show 0 ≤ Route.trackSlack by decide +kernel) pos
  have l := margins pos
  rw [departure] at late
  rw [saved,tollPart];grind

theorem paid_deletion {h fee : Rat} (positive : 0<rate) (room : h+1/2 ≤ rate)
    (nn : 0 ≤ h) (eps : 0 ≤ fee)
    (missed : z+rate*v ≤ x) (optional : z ≤ rate*u+fee) :
    h*v+z-u/2 ≤ h*x/rate+(rate-h-1/2)*u+fee := by
  have p := Rat.mul_le_mul_of_nonneg_left missed nn
  have t := Rat.mul_le_mul_of_nonneg_left optional
    (show 0 ≤ rate-h-1/2 by grind)
  have j := Rat.mul_nonneg nn eps
  have k := Rat.div_mul_cancel (a:=h*x) (Rat.ne_of_gt positive)
  apply Rat.le_of_mul_le_mul_right _ positive
  grind

theorem from_completed {h fee : Rat} (positive : h>0) (room : h+1/2 ≤ rate)
    (nn : 0 ≤ q) (over : h*u ≤ A)
    (bound : h*v+z-u/2 ≤ h*x/rate+(rate-h-1/2)*u+fee) :
    q*(h*v+z-u/2) ≤ q*(h*x/rate)+q*(rate-h-1/2)/h*A+q*fee := by
  have p := Rat.mul_le_mul_of_nonneg_left bound nn
  let g := q*(rate-h-1/2)
  have nonneg : 0 ≤ g := Rat.mul_nonneg nn (by grind)
  have t := Rat.mul_le_mul_of_nonneg_left over nonneg
  have z0 : g*u ≤ g/h*A := by
    apply Rat.le_of_mul_le_mul_right _ positive
    rw [show g/h*A*h=g/h*h*A by grind,Rat.div_mul_cancel (Rat.ne_of_gt positive)]
    grind
  unfold g at *;grind

theorem charge_optional (pos : 0 ≤ C) (nn : 0 ≤ q) (hi : q ≤ 1/5) (high : 3/2 < rate)
    (over : (1-3/2*q)*u ≤ A) (missed : z+rate*v ≤ x)
    (opt : z ≤ rate*u+Route.trackSlack*C) :
    q*tollPart q u v z ≤ q*((1-3/2*q)*x/rate)+q*(rate-3/2+3/2*q)/(1-3/2*q)*A+
      errorLimit C := by
  let h := 1-3/2*q
  have p : 0 < h := by unfold h;grind
  have w : h+1/2 ≤ rate := by unfold h;grind
  have m := Rat.mul_nonneg (show 0 ≤ Route.trackSlack by decide +kernel) pos
  have cap := paid_deletion (by grind : 0<rate) w (Rat.le_of_lt p) m missed opt
  have e := from_completed p w nn over cap
  have eq : rate-h-1/2=rate-3/2+3/2*q := by unfold h;grind
  rw [eq] at e
  have l : q*(Route.trackSlack*C) ≤ errorLimit C := by
    have := Rat.mul_le_mul_of_nonneg_right hi m
    have := Rat.mul_nonneg (Rat.le_of_lt tau_pos) pos
    have := margins pos;grind
  exact Rat.le_trans e (Rat.add_le_add_left.mpr l)

end OnlineRTSP.Deterministic
