import Candidate.Offline2087.Close
import Candidate.Offline2087.Table

/-! §§7.1–7.2. Rational constants, including a lower certificate for a radical.
Only the localized height and attachment estimates are discharged here. -/
namespace Offline2087.Tail
open Offline2087.Price

def g : Rat := 7/40
def q : Rat := 9/25
def p : Rat := 1/40
def t₀ : Rat := 3/100
def t₁ := (1+2*q)*t₀
def t₂ := (1+2*q)*t₁
def d := (1+2*q)*t₂ + 2*p*t₀
def low : Rat := 728578/1000000
def high : Rat := 759437/1000000
def cov := high*(3*g)*(3*q+p)/(4*30*30)
def rentAt (i : Nat) := (rent i : Rat)/10000000000
def T := ((tax 0:Rat)+tax 1+tax 2)/10000000000
def R := t₀*rentAt 0 + (t₁-t₀)*rentAt 1 + (t₂-t₁)*rentAt 2 + (1-t₂)*rentAt 3
def A := (a*a-d*d+t₀*t₀)/2
def U := g*(t₀+t₁+t₂)/2
def lower : Rat := 82377947561114293/500000000000000000
def gain : Rat := 956195/10000000
def cap : Rat := 3/2 - gain
def main : Rat := 20869/10000

theorem windows :
    0<t₀ ∧ t₀<t₁ ∧ t₁<t₂ ∧ t₂<d ∧ d<a ∧ a<1 ∧
    t₁-t₀=2*q*t₀ ∧ t₂-t₁=2*q*t₁ ∧ d-t₂=2*(q*t₂+p*t₀) ∧
    0<g ∧ 3*g<1 ∧ 0<q ∧ 0<p ∧ q+p<1 := by decide +kernel

theorem arithmetic :
    A=9467254567819/78125000000000 ∧ U=74529/5000000 ∧
    T=559999849/10000000000 ∧ R=34949861336209/625000000000000 ∧
    cov=1174849039/9600000000000 ∧
    R+cov-T=1265200384907/30000000000000000 ∧
    lower*lower ≤ 4*A*T ∧
    4*A*T < (lower+1/1000000000000000000)*(lower+1/1000000000000000000) ∧
    gain < lower-T/2+U-R-cov ∧ Q cap < main := by decide +kernel

theorem radical (h : Rat) (hp : 0 < h) : lower ≤ A/h+T*h := by
  have t : 0 < 4*T := by decide +kernel
  have e := Rat.div_mul_cancel (a:=A) (Rat.ne_of_gt hp)
  have z := congrArg (fun v => v * (4*T)) e
  have b : lower*lower ≤ 4*A*T := by decide +kernel
  have l := nonneg_sq (2*T*h-lower)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos t hp)
  grind

theorem phase (h : Rat) (l : 36/25 < h) (r : h ≤ 3/2) :
    low ≤ 1-(a-d+t₀)/h ∧ 1-(a-d)/h ≤ high ∧ 0 < 1-(a-d)/h := by
  have hp : 0 < h := by grind
  have f := Rat.div_mul_cancel (a:=a-d+t₀) (Rat.ne_of_gt hp)
  have e := Rat.div_mul_cancel (a:=a-d) (Rat.ne_of_gt hp)
  unfold low high d t₂ t₁ t₀ q p a at *
  refine ⟨?_,?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ hp;grind
  · apply Rat.le_of_mul_le_mul_right _ hp;grind
  · exact (Rat.mul_lt_mul_right hp).mp (by grind)

theorem height_core (b r L u t ga h xi lam H extra : Rat)
    (hs : h ≤ 3/2-xi) (nn : 0 ≤ xi) (ls : lam ≤ 1)
    (budget : H ≤ 3/2-b-u+extra+lam*(r-t*(1-xi)))
    (tp : 0 ≤ t) (rad : L ≤ b+t*h)
    (rt : 0 ≤ r-t) (g0 : ga < L-t/2+u-r) :
    H ≤ 3/2-ga+extra := by
  have tt := Rat.mul_le_mul_of_nonneg_left hs tp
  have zz := Rat.mul_nonneg tp nn
  have m := Rat.mul_le_mul_of_nonneg_right ls (show 0 ≤ r-t*(1-xi) by grind)
  grind

theorem scalar_height (h xi lam H extra : Rat)
    (hp : 0<h) (hs : h ≤ 3/2-xi) (nn : 0 ≤ xi)
    (ls : lam ≤ 1)
    (budget : H ≤ 3/2-A/h-U+extra+lam*(R+cov-T*(1-xi))) :
    H ≤ cap+extra := by
  exact height_core (A/h) (R+cov) lower U T gain h xi lam H extra hs nn ls budget
    (by decide +kernel) (radical h hp) (by decide +kernel) (by decide +kernel)

def error (m D P : Rat) := (4*m+44)*D+(2*m+5+4*(3*q+p))*P
def allowance (m D P : Rat) := 500*(m+1)*(D+P)

theorem error_parts (m D P : Rat) :
    2*m*P + 2*(m+1)*D + 2*P + (4*(3*q+p)*P+42*D) + 3*P + 2*m*D =
    error m D P := by unfold error;grind

theorem error_bound (m D P : Rat) (mn : 0 ≤ m) (dn : 0 ≤ D) (pn : 0 ≤ P) :
    error m D P ≤ allowance m D P := by
  have md := Rat.mul_nonneg mn dn
  have mp := Rat.mul_nonneg mn pn
  unfold error allowance q p
  grind

theorem grouped_estimate (h xi lam H e W V m D P : Rat)
    (hp : 0<h) (hs : h ≤ 3/2-xi) (nn : 0 ≤ xi) (ls : lam ≤ 1)
    (budget : H ≤ 3/2-A/h-U+P+lam*(R+cov-T*(1-xi)))
    (en : 0 ≤ e) (run : Branch (H+2*P) e W)
    (mn : 0 ≤ m) (dn : 0 ≤ D) (pn : 0 ≤ P)
    (account : V ≤ W+2*m*P+2*(m+1)*D+2*P+(4*(3*q+p)*P+42*D)+2*m*D) :
    V ≤ main + allowance m D P := by
  have height := scalar_height _ _ _ _ _ hp hs nn ls budget
  have done := actual_branch _ _ _ en run
  have a₁ := (monotone_and_slope (H+2*P) (cap+3*P) (by grind)).1
  have a₂ := (monotone_and_slope cap (cap+3*P) (by grind)).2
  have a₃ : Q cap < main := by decide +kernel
  have cost := error_parts m D P
  have slack := error_bound m D P mn dn pn
  grind

end Offline2087.Tail
