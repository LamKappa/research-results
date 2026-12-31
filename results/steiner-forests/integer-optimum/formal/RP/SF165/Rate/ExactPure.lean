import RP.SF165.Rate.Exact
import RP.SF165.Rate.Board

namespace R65.Rate.Fast
open Cfg
local notation "F" => Fr.ofRat

@[simp] theorem val_ite (p : Prop) [Decidable p] (x y : Fr) :
    (if p then x else y).val = if p then x.val else y.val := by split <;> rfl

def upper (l : List Plan) (f : Plan → Fr) :=
  l.foldr (fun p z => max (f p) z) (-100 : Fr)

theorem val_upper (l : List Plan) (g : Plan → Fr) (f : Plan → ℚ)
    (hf : ∀ p, (g p).val = f p) : (upper l g).val = Rate.upper l f := by
  induction l with
  | nil => exact (show (-100 : Fr).val = -100 by simp)
  | cons p l ih =>
    change (max (g p) (upper l g)).val = max (f p) (Rate.upper l f)
    rw [Fr.val_max,hf,ih]

def norm (s f j : Fr) :=
  max (F pureBase + (s-j)*F d)
    (upper (menu .ordinary) (fun P => (F a + f*F P.c)/2 + (s-j)*F P.x))

@[simp] theorem norm_ok (s f j : Fr) :
    (norm s f j).val = normMax s.val f.val j.val := by
  unfold normMax norm
  rw [Fr.val_max]
  refine congrArg₂ (max : ℚ → ℚ → ℚ) ?_ ?_
  · simp [basic]
  exact val_upper _ _ _ (fun P => by simp [ordCost])

def ds (h : Fr) (P : Plan) := min (F P.z/2) (F P.ell/6+h*F P.z/4)
def psi (h : Fr) (P : Plan) := min (F P.far) (F P.ell/6+F portion*h*F P.z/4)
def A1 (h : Fr) (secure : Bool) (P : Plan) :=
  let T := F (target P)
  let lo := max (max (F P.half/2) (T-F P.ell/6-h*F P.z*(2-F portion)/4+F P.rho))
    (max (T-F P.g1-F P.ell/6-h*F P.z/4+F P.rho) (T+2*F P.g2-F P.ell/6-F P.z+F P.rho))
  if secure then lo else max lo (max (T+2*F P.g1-F P.z/2+F P.rho) (T-F P.g2-F P.z/2+F P.rho))

def A2 (secure : Bool) (P : Plan) :=
  let T := F (target P)
  let hi := max (T-F P.g1) (T+2*F P.g2)
  if secure then hi else max hi (T+2*F P.g1)

def B1 (h : Fr) (secure : Bool) (P : Plan) :=
  max (A1 h secure P) (F P.half-F P.J-F P.lam-ds h P+F P.rho)
def B2 (secure : Bool) (P : Plan) :=
  max (A2 secure P) (F P.half-F P.J-F P.lam)
def E1 (h : Fr) (secure : Bool) (P : Plan) :=
  if secure then A1 h secure P else max (A1 h secure P) (F P.half-F P.L-F P.z+F P.rho)
def E2 (secure : Bool) (P : Plan) :=
  if secure then A2 secure P else max (A2 secure P) (F P.half-F P.L-F P.z/2)

@[simp] theorem ds_ok (h : Fr) (P : Plan) :
    (ds h P).val = Rate.ds h.val P := by
  simp [ds,Rate.ds]
@[simp] theorem psi_ok (h : Fr) (P : Plan) :
    (psi h P).val = Rate.psi h.val P := by
  simp [psi,Rate.psi]
@[simp] theorem A1_ok (h : Fr) (sc : Bool) (P : Plan) :
    (A1 h sc P).val = Rate.A1 h.val sc P := by
  simp [A1,Rate.A1]
@[simp] theorem A2_ok (sc : Bool) (P : Plan) :
    (A2 sc P).val = Rate.A2 sc P := by
  simp [A2,Rate.A2]
@[simp] theorem B1_ok (h : Fr) (sc : Bool) (P : Plan) :
    (B1 h sc P).val = Rate.B1 h.val sc P := by
  simp [B1,Rate.B1]
@[simp] theorem B2_ok (sc : Bool) (P : Plan) :
    (B2 sc P).val = Rate.B2 sc P := by
  simp [B2,Rate.B2]
@[simp] theorem E1_ok (h : Fr) (sc : Bool) (P : Plan) :
    (E1 h sc P).val = Rate.E1 h.val sc P := by
  simp [E1,Rate.E1]
@[simp] theorem E2_ok (sc : Bool) (P : Plan) :
    (E2 sc P).val = Rate.E2 sc P := by
  simp [E2,Rate.E2]

def core (s f q : Fr) (P : Plan) :=
  (s-1-q)*F P.x+s*(F P.y-F P.z)-(1+max 0 (2*q-1-f))*F P.rest/2-(1+q)*(F P.U+F P.ell)/2

def ordinaryCapDue (q : Fr) (last : Bool) (P : Plan) :=
  let z := F P.half+F P.L+q*(F P.z/2-F P.rho)
  if last then max z (F P.half+F P.J-F P.rho) else z

def regularDue (h f q : Fr) (last secure : Bool) (P : Plan) :=
  let m := min q f
  let z := max ((f-m)*B1 h secure P + m*B2 secure P + F P.lam*min (2*q-1) f)
    ((f-m)*E1 h secure P + m*E2 secure P)
  (if last then max z (f*(F P.half+F P.J)) else z) - F P.rho -
    max 0 (q-f)*(psi h P-F P.rho)

def pureCost (k : Kind) (s f h q : Fr) (last sc : Bool) (P : Plan) :=
  core s f q P + max (f*F P.half) (s*F P.z +
    if k == .capOrd then ordinaryCapDue q last P else regularDue h f q last sc P)

theorem pureCost_ok (k : Kind) (s f h q : Fr) (last sc : Bool) (P : Plan) :
    (pureCost k s f h q last sc P).val =
    Rate.pureCost k s.val f.val h.val q.val last sc P := by
  simp [pureCost,Rate.pureCost,core,Rate.core,hinge,ordinaryCapDue,Rate.ordinaryCapDue,
    regularDue,Rate.regularDue,back,spare]

def pureMax (k : Kind) (s f h : ℚ) (sc : Bool) (cut : Cut) :=
  upper primary (pureCost k (F s) (F f) (F h) (F (cut.atF f)) (cut == .one) sc)

@[simp] theorem pureMax_ok (k : Kind) (s f h : ℚ) (sc : Bool) (cut : Cut) :
    (pureMax k s f h sc cut).val = Rate.pureMax k s f h sc cut :=
  val_upper _ _ _ (fun P => by simp [pureCost_ok])

end R65.Rate.Fast
