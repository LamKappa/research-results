import Candidate.HeadHinge
namespace OnlineRTSP.HeadRule
open Bernstein Listing
open Deterministic hiding Pack

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}

theorem Bounds.release (u : Bounds tag (F*M*M*p) q) : Bounds tag p (q/(F*M*M)) := by
  have eq := Rat.div_mul_cancel (a:=q) (Rat.ne_of_gt mpos)
  unfold Bounds at *
  cases tag <;> simp only [Bool.false_eq_true,ite_false,ite_true] at u ⊢ <;>
    apply Rat.le_of_mul_le_mul_right _ mpos <;> rw [eq] <;> grind

theorem from_knot (side : Bool) (a : Sized x y A b) (e : Sized x y B Y)
    (z : Int×Int) (pos : 0≤z.1) (h : 0<Y) (eq : p*Y=b) :
    ∃ u, Expansion x y 2 (hingePoly side A B z) (F*M*M*u) ∧
      Bounds side (Y*Y*((rateKnot z).2*sq (Deterministic.positive (p-(rateKnot z).1)))) u := by
  obtain ⟨l,i,j⟩ := piece_high side a e z pos
  refine ⟨l/(F*M*M),i.change ?_,Bounds.release ?_⟩
  · rw [Rat.mul_comm (F*M*M),Rat.div_mul_cancel (Rat.ne_of_gt mpos)]
  · rw [scaled_hinge h eq];exact j

theorem knot_sum (side : Bool) (a : Sized x y A b) (e : Sized x y B Y)
    (z : List (Int×Int)) (pos : ∀ v∈z,0≤v.1) (h : 0<Y) (eq : p*Y=b) :
    ∃ u, Expansion x y 2 (surcharge side A B z) (F*M*M*u) ∧
      Bounds side (Y*Y*Listing.fees (z.map rateKnot) p) u := by
  induction z with
  | nil =>
    refine ⟨0,(expansion_zero ..).change (by rw [Rat.mul_zero]),?_⟩
    change Bounds side (Y*Y*0) 0;rw [Rat.mul_zero];exact Bounds.left ..
  | cons z l ih =>
    obtain ⟨v,j,k⟩ := ih (fun u m => pos _ (.tail _ m))
    obtain ⟨w,t,m⟩ := from_knot side a e z (pos _ (.head _)) h eq
    refine ⟨w+v,(t.add j).change (by rw [Rat.mul_add]),?_⟩
    change Bounds side (Y*Y*((rateKnot z).2*sq (Deterministic.positive (p-(rateKnot z).1))+
        Listing.fees (l.map rateKnot) p)) _
    rw [Rat.mul_add];exact m.add k

theorem knots_ok (j : Nat) : ∀ v∈(raw j).knots,0≤v.1 := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide +kernel
  | _+6 => intro v m;contradiction

theorem fee_principal (a : Sized x y A b) (e : Sized x y B Y) (eq : p*Y=b) (r : Raw) :
    Expansion x y 2 (mainFee A B r) (F*M*M*(Y*Y*Listing.value r.read.base p)) := by
  have k := (a.exactVal.mul a.exactVal).scale r.k
  have l := (a.exactVal.mul e.exactVal).scale r.b
  have c := (e.exactVal.mul e.exactVal).scale r.c
  apply (((k.add l).add c).scale 1000000).change
  rw [←eq,money,Rat.intCast_ofNat]
  dsimp only [Raw.read,Listing.value];grind

theorem compute_fee (side : Bool) (a : Sized x y A b) (e : Sized x y B Y) (h : 0<Y)
    (eq : p*Y=b) (j : Nat) :
    ∃ u, Expansion x y 2 (compute side A B j) (F*M*M*u) ∧ Bounds side (Y*Y*loss j p 0) u := by
  obtain ⟨v,k,l⟩ := knot_sum side a e (raw j).knots (knots_ok _) h eq
  have m := fee_principal a e eq (raw j)
  refine ⟨Y*Y*Listing.value (raw j).read.base p+v,(m.add k).change (by rw [Rat.mul_add]),?_⟩
  have z : loss j p 0=Listing.flat (raw j).read p := by
    rw [loss,←raw_exact]
    split <;> grind
  rw [z,Listing.flat,Rat.mul_add]
  exact (Bounds.left ..).add l

end OnlineRTSP.HeadRule

