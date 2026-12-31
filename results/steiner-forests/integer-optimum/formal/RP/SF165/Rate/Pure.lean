import RP.SF165.Rate.Plans

/-! Pure position dues. The protected price is used solely in the structural
receipts. An upper bound from the five cuts will be extended to every crossing
fraction below. The extra J test is required at the endpoint 1. -/
namespace R65.Rate
open Cfg

def upper (plans : List Plan) (cost : Plan → ℚ) : ℚ :=
  plans.foldr (fun p z => max (cost p) z) (-100)

theorem le_upper {l : List Plan} {p : Plan} (hp : p ∈ l) (h : Plan → ℚ) : h p ≤ upper l h := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    change h p ≤ max (h q) (upper l h)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_max_left _ _
    · exact (ih hp).trans (le_max_right _ _)

inductive Cut
  | zero | half | fraction | middle | one
  deriving DecidableEq
def cuts := [Cut.zero,.half,.fraction,.middle,.one]

def Cut.atF (f : ℚ) : Cut → ℚ
  | .zero => 0
  | .half => 1/2
  | .fraction => f
  | .middle => (1+f)/2
  | .one => 1

def ordCost (s f j : ℚ) (P : Plan) :=
  (a+f*P.c)/2+(s-j)*P.x

def basic (s j : ℚ) := pureBase + (s-j)*d
def normMax (s f j : ℚ) := max (basic s j) (upper (menu .ordinary) (ordCost s f j))

def ds (h : ℚ) (P : Plan) := min (P.z/2) (P.ell/6+h*P.z/4)
def psi (h : ℚ) (P : Plan) := min P.far (P.ell/6+portion*h*P.z/4)
def target (P : Plan) := (a+P.c)/3

def A1 (h : ℚ) (secure : Bool) (P : Plan) :=
  let T := target P
  let lo := max (max (P.half/2) (T-P.ell/6-h*P.z*(2-portion)/4+P.rho))
    (max (T-P.g1-P.ell/6-h*P.z/4+P.rho) (T+2*P.g2-P.ell/6-P.z+P.rho))
  if secure then lo else max lo (max (T+2*P.g1-P.z/2+P.rho) (T-P.g2-P.z/2+P.rho))

def A2 (secure : Bool) (P : Plan) :=
  let T := target P
  let hi := max (T-P.g1) (T+2*P.g2)
  if secure then hi else max hi (T+2*P.g1)

def B1 (h : ℚ) (secure : Bool) (P : Plan) :=
  max (A1 h secure P) (P.half-P.J-P.lam-ds h P+P.rho)
def B2 (secure : Bool) (P : Plan) :=
  max (A2 secure P) (P.half-P.J-P.lam)
def E1 (h : ℚ) (secure : Bool) (P : Plan) :=
  if secure then A1 h secure P else max (A1 h secure P) (P.half-P.L-P.z+P.rho)
def E2 (secure : Bool) (P : Plan) :=
  if secure then A2 secure P else max (A2 secure P) (P.half-P.L-P.z/2)

def hinge (f q : ℚ) := max 0 (2*q-1-f)
def back (f q : ℚ) := min (2*q-1) f
def spare (f q : ℚ) := max 0 (q-f)
def core (s f q : ℚ) (P : Plan) :=
  (s-1-q)*P.x+s*(P.y-P.z)-(1+hinge f q)*P.rest/2-(1+q)*(P.U+P.ell)/2

def ordinaryCapDue (q : ℚ) (last : Bool) (P : Plan) :=
  let z := P.half+P.L+q*(P.z/2-P.rho)
  if last then max z (P.half+P.J-P.rho) else z

def regularDue (h f q : ℚ) (last secure : Bool) (P : Plan) :=
  let m := min q f
  let z := max ((f-m)*B1 h secure P + m*B2 secure P + P.lam*back f q)
    ((f-m)*E1 h secure P + m*E2 secure P)
  (if last then max z (f*(P.half+P.J)) else z) - P.rho - spare f q*(psi h P-P.rho)

def pureCost (k : Kind) (s f h q : ℚ) (last secure : Bool) (P : Plan) :=
  core s f q P + max (f*P.half) (s*P.z +
    if k == .capOrd then ordinaryCapDue q last P else regularDue h f q last secure P)

def pureMax (k : Kind) (s f h : ℚ) (secure : Bool) (cut : Cut) :=
  upper primary (pureCost k s f h (cut.atF f) (cut == .one) secure)

end R65.Rate
