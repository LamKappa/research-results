import Candidate.PriceFacet
namespace OnlineRTSP.Enclose
open Listing Deterministic

def num (n : Int) := const (pt n)
def coeff (i : Nat) := num (facet i).price
def addFees (l : List (Int × Int)) (s : Jet) :=
  l.foldr (fun z t => ((num z.2).mul (s.sub (num z.1)).plusSquare).add t) zero
def Facet.eval (f : Facet) (s : Jet) :=
  ((((num f.k).mul s.squared).add ((num f.b).mul s)).add (num f.c)).add (addFees f.parts s)
def expense (i : Nat) (s t : Jet) :=
  let g := (facet i).eval s
  if i=5 then g.sub ((s.squared.mul t).mul ((num c1).add (t.mul (num c2)))) else g
variable {p q x y u v : Rat} {s t : Jet} {i j : Nat}

theorem jnum (p q : Rat) (n : Int) : Estimate p q (num n) (read n) (read n) :=
  const_ok (pt_ok n) p q

theorem jcoeff (p q : Rat) (i : Nat) :
    Estimate p q (coeff i) (row i).price (row i).price := by
  rw [←fit];exact jnum .. 

theorem Estimate.fees_at (a : Estimate p q s x u) (l : List (Int × Int)) :
    Estimate p q (addFees l s) (fees (l.map decode) x) (fees (l.map decode) u) := by
  induction l with
  | nil => exact jz p q
  | cons z l ih => exact ((jnum p q z.2).mul (a.sub (jnum p q z.1)).hinge).add ih

theorem Estimate.flat_at (a : Estimate p q s x u) (f : Facet) :
    Estimate p q (f.eval s) (flat f.model x) (flat f.model u) := by
  have k := (((jnum p q f.k).mul a.square).add ((jnum p q f.b).mul a)).add (jnum p q f.c)
  apply (k.add (a.fees_at f.parts)).simple <;>
    dsimp only [flat,Facet.model,Listing.value,sq] <;> grind

theorem Estimate.loss_at (a : Estimate p q s x u) (b : Estimate p q t y v) (i : Nat) :
    Estimate p q (expense i s t) (loss i x y) (loss i u v) := by
  have e := a.flat_at (facet i)
  rw [fit] at e
  unfold expense loss
  by_cases k : i=5
  · simp only [ite_eq_left k]
    have r := (a.square.mul b).mul ((jnum p q c1).add (b.mul (jnum p q c2)))
    rw [fit1,fit2] at r
    apply (e.sub r).simple <;> grind
  · simp only [ite_eq_right k];apply e.simple <;> grind

end OnlineRTSP.Enclose
