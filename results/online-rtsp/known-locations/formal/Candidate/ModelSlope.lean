import Candidate.ModelBound
namespace OnlineRTSP.Enclose
open Listing Deterministic

def gradFees (l : List (Rat × Rat)) (x y : Rat) :=
  sumOn l (fun z => z.2*sec (x-z.1) (y-z.1))

def grad (i : Nat) (x y : Rat) :=
  let f := row i
  (x+y)*f.base.k+f.base.b+gradFees f.pieces x y

def gradPart (l : List (Int × Int)) (s t : Jet) :=
  l.foldr (fun z m => ((num z.2).mul ((s.sub (num z.1)).secant (t.sub (num z.1)))).add m) zero

def divided (i : Nat) (s t : Jet) :=
  let f := facet i
  (((s.add t).mul (num f.k)).add (num f.b)).add (gradPart f.parts s t)
variable {p q x y u v : Rat} {s t : Jet} {i j : Nat}

theorem fee_delta (l : List (Rat × Rat)) (x y : Rat) :
    gradFees l x y*(x-y)=fees l x-fees l y := by
  induction l with
  | nil => change 0*(x-y)=0-0;grind
  | cons z l ih =>
    have e := sec_identity (x-z.1) (y-z.1)
    rw [show x-z.1-(y-z.1)=x-y by grind] at e
    change (z.2*sec (x-z.1) (y-z.1)+gradFees l x y)*(x-y)=
      z.2*sq (Deterministic.positive (x-z.1))+fees l x-
      (z.2*sq (Deterministic.positive (y-z.1))+fees l y)
    have := congrArg (fun k => z.2*k) e
    grind

theorem grad_exact (k : i≠5) (x y X : Rat) :
    grad i x y*(x-y)=loss i x X-loss i y 0 := by
  have e := fee_delta (row i).pieces x y
  simp only [grad,loss,ite_eq_right k,flat,Listing.value];grind

theorem Estimate.grad_part (a : Estimate p q s x u) (b : Estimate p q t y v)
    (l : List (Int × Int)) :
    Estimate p q (gradPart l s t) (gradFees (l.map decode) x y) (gradFees (l.map decode) u v) := by
  induction l with
  | nil => exact jz p q
  | cons z l ih =>
    have k := jnum p q z.1
    exact ((jnum p q z.2).mul ((a.sub k).secant (b.sub k))).add ih

theorem Estimate.divided_at (a : Estimate p q s x u) (b : Estimate p q t y v) (i : Nat) :
    Estimate p q (divided i s t) (grad i x y) (grad i u v) := by
  unfold grad;rw [←fit]
  exact (((a.add b).mul (jnum p q (facet i).k)).add (jnum p q (facet i).b)).add
    (a.grad_part b (facet i).parts)

end OnlineRTSP.Enclose
