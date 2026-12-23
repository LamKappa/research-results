import Candidate.SmoothCorrection
namespace OnlineRTSP.Listing
open Deterministic
variable {x y w z r a b k p q e d c : Rat} {f g : Rat → Rat}


def fifthK := (row 5).base.k-s1-s2

theorem fifth_k : 0 ≤ fifthK := by decide +kernel

theorem fifth_hinges : ∀ z ∈ (row 5).pieces, 0 ≤ z.2 := by
  have h : (row 5).pieces.all (fun z => decide (0 ≤ z.2))=true := by decide +kernel
  simpa using h

def perspective (p r s : Rat) := s*loss 5 (p/s) (1-r/s)

def costOf (p r s : Rat) :=
  sq p*(fifthK*s⁻¹+s1*r*(s⁻¹*s⁻¹)+s2*r*quadraticPart r s)+
    ((row 5).base.c*s+(row 5).base.b*p)+s*fees (row 5).pieces (p/s)

theorem core_identity (p r : Rat) (pos : 0 < x) : costOf p r x=perspective p r x := by
  have pay := (pos_inverse pos).2.1
  have e := (show x*(p*x⁻¹)=p by rw [Rat.mul_comm p,←Rat.mul_assoc,pay,Rat.one_mul])
  have z := congrArg (fun y => ((row 5).base.k*(p*x⁻¹)+(row 5).base.b)*y) e
  have v := congrArg (fun y => (1-r*x⁻¹)*(s1+s2*(1-r*x⁻¹))*(p*x⁻¹)*y) e
  simp only [costOf,fifthK,quadraticPart,perspective,loss,flat,value,ite_true,sq,Rat.div_def]
  grind

theorem Mixture.five (m : Mixture x y z w r) (p : Rat) : Convex x y z w (perspective p r) := by
  have v := Rat.mul_nonneg surcharge.1 m.residual
  have u := Rat.mul_nonneg surcharge.2.1 m.residual
  have t := ((m.inverse.times fifth_k).plus (m.squareInv.times v)).plus (m.adjustment.times u)
  have a := (t.times (sq_nn p)).plus (m.affine (row 5).base.c ((row 5).base.b*p))
  have h : Convex x y z w (costOf p r) := a.plus (m.hinges p fifth_hinges)
  exact h.congr (core_identity _ _ m.nx) (core_identity _ _ m.ny) (core_identity _ _ m.nz)

def retainedValue (p X d v : Rat) :=
  v+(1-v)*guarantee 5 ((p-d)/(1-v)) 0 ((X-v)/(1-v))

theorem ratio_change (X : Rat) (h : 0 < 1-z) :
    (X-z)/(1-z)=1-(1-X)/(1-z) := by
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ h <;>
    have a := Rat.div_mul_cancel (a:=X-z) (Rat.ne_of_gt h) <;>
    have b := Rat.div_mul_cancel (a:=1-X) (Rat.ne_of_gt h) <;> grind

theorem as_price (p X d : Rat) (h : 0 < 1-z) :
    retainedValue p X d z=z+(p-d)-perspective (p-d) (1-X) (1-z) := by
  have u := Rat.div_mul_cancel (a:=p-d) (Rat.ne_of_gt h)
  rw [retainedValue,guarantee,ratio_change _ h,perspective,Rat.mul_zero];grind

theorem concave (p X d z w : Rat)
    (mix : Mixture 1 (1-d) (1-z) w (1-X)) :
    (1-w)*retainedValue p X d 0+w*retainedValue p X d d ≤ retainedValue p X d z := by
  have t := mix.five (p-d)
  unfold Convex at t
  rw [as_price _ _ _ (by decide +kernel : (0:Rat) < 1-0),
    as_price _ _ _ mix.ny,as_price _ _ _ mix.nz]
  rw [show (1:Rat)-0=1 by decide +kernel]
  have := mix.atValue
  grind

end OnlineRTSP.Listing
