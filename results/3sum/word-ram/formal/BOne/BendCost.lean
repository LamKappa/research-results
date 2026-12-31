import BOne.BendPenalty
import BOne.BendTangent

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Complete penalized cost along a signed transverse line. -/
variable {d p q k t T U a b x y ε : ℝ}

def fee (d p q : ℝ) := value d (p+q) + value d (p-q)
def feeD (d p q k : ℝ) := grad d (p+q)*(1-k)+grad d (p-q)*(-1-k)
def feeDD (d p q k : ℝ) := curve d (p+q)*(1-k)^2+curve d (p-q)*(-1-k)^2

def price (d p q k T U ε : ℝ) := both initial (d,p,q,k) T U + π*ε*fee d p q
def rate (d p q k T U ε : ℝ) := both first (d,p,q,k) T U + π*ε*feeD d p q k
def accel (d p q k T U ε : ℝ) := both second (d,p,q,k) T U + π*ε*feeDD d p q k

theorem plus_line (p q k x : ℝ) :
    HasDerivAt (fun u => (p-k*u)+(q+u)) (1-k) x := by
  have h := hasDerivAt_id' x
  convert! (((h.const_mul k).const_sub p).add (h.const_add q)) using 1
  ring
theorem minus_line (p q k x : ℝ) :
    HasDerivAt (fun u => (p-k*u)-(q+u)) (-1-k) x := by
  have h := hasDerivAt_id' x
  convert! (((h.const_mul k).const_sub p).sub (h.const_add q)) using 1
  ring

theorem fee_diff (d p q k x : ℝ) :
    HasDerivAt (fun u => fee d (p-k*u) (q+u)) (feeD d (p-k*x) (q+x) k) x :=
  ((grad_diff d _).comp x (plus_line p q k x)).add
    ((grad_diff d _).comp x (minus_line p q k x))

theorem feeD_diff (d p q k x : ℝ) :
    HasDerivAt (fun u => feeD d (p-k*u) (q+u) k) (feeDD d (p-k*x) (q+x) k) x := by
  have h := (((curve_diff d _).comp x (plus_line p q k x)).mul_const (1-k)).add
    (((curve_diff d _).comp x (minus_line p q k x)).mul_const (-1-k))
  convert! h using 1
  unfold feeDD
  ring

theorem price_diff (d q ε : ℝ) (hp : 0 < p-k*x) (ht : Span T) (hu : Span U) :
    HasDerivAt (fun u => price d (p-k*u) (q+u) k T U ε)
      (rate d (p-k*x) (q+x) k T U ε) x :=
  (deriv_both good_initial good_first next_term d q hp ht hu).add
    ((fee_diff d p q k x).const_mul _)

theorem rate_diff (d q ε : ℝ) (hp : 0 < p-k*x) (ht : Span T) (hu : Span U) :
    HasDerivAt (fun u => rate d (p-k*u) (q+u) k T U ε)
      (accel d (p-k*x) (q+x) k T U ε) x :=
  (deriv_both good_first good_second next_first d q hp ht hu).add
    ((feeD_diff d p q k x).const_mul _)

end BOne.Bend
