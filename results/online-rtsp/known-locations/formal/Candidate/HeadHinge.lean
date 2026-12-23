import Candidate.HeadFees
import Candidate.RateWindow
namespace OnlineRTSP.HeadRule
open Bernstein Listing
open Deterministic hiding Pack

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}

def goal (p X : Rat) := p-(loss 0 p 0-discountFactor X*sq p)
def priceGap (p X : Rat) := loss 0 p 0-discountFactor X*sq p

def Bounds (side : Bool) (x y : Rat) := if side then x≤y else y≤x

def usePiece (side : Bool) (A B : Level) (z : Int×Int) :=
  let U := A.mul 1000
  let V := B.mul z.1
  if V.le U then true else
  if U.le V then false else if side then decide (0≤z.2) else decide (z.2<0)

def hingePoly (side : Bool) (A B : Level) (z : Int×Int) : Pack :=
  let q := ((A.mul 1000).sub (B.mul z.1)).pack
  if usePiece side A B z then q.square.mul z.2 else val 0

def surcharge (side : Bool) (A B : Level) (l : List (Int×Int)) :=
  l.foldr (fun z acc => (hingePoly side A B z).plus acc) (val 0)

def mainFee (A B : Level) (r : Raw) :=
  (((A.pack.square.mul r.k).plus ((A.pack.prod B.pack).mul r.b)).plus (B.pack.square.mul r.c)).mul 1000000

def compute (side : Bool) (A B : Level) (j : Nat) :=
  (mainFee A B (raw j)).plus (surcharge side A B (raw j).knots)

theorem mpos : 0<F*M*M := Rat.mul_pos (Rat.mul_pos coins_pos scale_pos) scale_pos
theorem money : F=10000000000000 := by decide +kernel

theorem expansion_zero (x y : Rat) (k : Nat) : Expansion x y k (val 0) 0 := by
  refine ⟨[],fun _ m => False.elim (by contradiction),rfl,?_,rfl⟩
  exact Int.le_refl _

theorem Bounds.add {tag : Bool} (e : Bounds tag p q) (k : Bounds tag a b) :
    Bounds tag (p+a) (q+b) := by unfold Bounds at *;split at * <;> grind

theorem Bounds.left (tag : Bool) (v : Rat) : Bounds tag v v := by unfold Bounds;split <;> exact Rat.le_refl

theorem Bounds.times {tag : Bool} (e : Bounds tag p q) (u : 0 ≤ a) :
    Bounds tag (a*p) (a*q) := by
  cases tag <;> exact Rat.mul_le_mul_of_nonneg_left e u

theorem scaled_hinge (h : 0<Y) (e : p*Y=b) (z : Int×Int) :
    (F*M*M)*(Y*Y*((rateKnot z).2*sq (Deterministic.positive (p-(rateKnot z).1)))) =
     (z.2:Rat)*sq (Deterministic.positive (M*(1000*b-(z.1:Rat)*Y))) := by
  let u := p-(rateKnot z).1
  have eq : M*(1000*b-(z.1:Rat)*Y)=M*1000*Y*u := by
    unfold u;rw [←e];dsimp only [rateKnot];grind
  have nn := Rat.mul_pos (Rat.mul_pos scale_pos (by decide +kernel : (0:Rat)<1000)) h
  have f : Deterministic.positive (M*(1000*b-(z.1:Rat)*Y))=
    M*1000*Y*Deterministic.positive u := by
    rw [eq];unfold Deterministic.positive
    by_cases pos : 0≤u
    · have := Rat.mul_nonneg (Rat.le_of_lt nn) pos;grind
    · have := Rat.mul_nonneg (Rat.le_of_lt nn) (show 0≤-u by grind);grind
  rw [f,money]
  change _*(Y*Y*((z.2:Rat)/10000000*sq (Deterministic.positive u)))=_
  unfold sq;grind

theorem piece_high (side : Bool) (a : Sized x y A b) (e : Sized x y B Y)
    (z : Int×Int) (pos : 0≤z.1) :
    let t := M*(1000*b-(z.1:Rat)*Y)
    ∃ l, Expansion x y 2 (hingePoly side A B z) l ∧ Bounds side
      ((z.2:Rat)*sq (Deterministic.positive t)) l := by
  have i : Sized x y (A.mul 1000) (1000*b) := by
    have l := a.scaleBy (show (0:Int)≤1000 by decide)
    rwa [Rat.intCast_ofNat] at l
  have j := e.scaleBy pos
  have f := (i.subtract j).exactVal
  have enc := (f.mul f).scale z.2
  let t := M*(1000*b-(z.1:Rat)*Y)
  have cap : sq (Deterministic.positive t)≤sq t := by
    have u := sq_nn t
    by_cases w : 0≤t
    · rw [show Deterministic.positive t=t by unfold Deterministic.positive;grind];exact Rat.le_refl
    · rw [show Deterministic.positive t=0 by unfold Deterministic.positive;grind,
        show sq 0=0 by decide +kernel];exact u
  by_cases h : (B.mul z.1).le (A.mul 1000)=true
  · simp only [hingePoly,usePiece,h,ite_true]
    have m := j.atMost i h
    have u : 0≤t := Rat.mul_nonneg (Rat.le_of_lt scale_pos) (by grind)
    have b0 : Deterministic.positive t=t := by unfold Deterministic.positive;grind
    refine ⟨_,enc,?_⟩
    rw [b0];exact Bounds.left .. 
  by_cases h1 : (A.mul 1000).le (B.mul z.1)=true
  · simp only [hingePoly,usePiece,ite_eq_right h,h1,ite_true,ite_false,Bool.false_eq_true]
    have m := i.atMost j h1
    have u : t≤0 := by
      have := Rat.mul_nonneg (Rat.le_of_lt scale_pos) (show 0≤-(1000*b-(z.1:Rat)*Y) by grind)
      unfold t;grind
    have b0 : Deterministic.positive t=0 := by unfold Deterministic.positive;grind
    refine ⟨_,expansion_zero ..,?_⟩
    rw [b0,show sq 0=0 by decide +kernel,Rat.mul_zero];exact Bounds.left ..
  simp only [hingePoly,usePiece,ite_eq_right h,ite_eq_right h1]
  have hit := sq_nn (Deterministic.positive t)
  by_cases k : 0≤z.2
  · have n := Rat.intCast_le_intCast.mpr k;rw [Rat.intCast_zero] at n
    cases side
    · simp only [Bool.false_eq_true,ite_false,decide_eq_false (by omega : ¬z.2<0)]
      exact ⟨_,expansion_zero ..,Rat.mul_nonneg n hit⟩
    · simp only [ite_true,decide_eq_true k]
      exact ⟨_,enc,Rat.mul_le_mul_of_nonneg_left cap n⟩
  · have n := Rat.intCast_lt_intCast.mpr (show z.2<0 by omega)
    rw [Rat.intCast_zero] at n
    have pos : 0≤ -(z.2:Rat) := by grind
    cases side
    · simp only [Bool.false_eq_true,ite_false,decide_eq_true (by omega : z.2<0),ite_true]
      have u := Rat.mul_le_mul_of_nonneg_left cap pos
      refine ⟨_,enc,?_⟩
      change (z.2:Rat)*sq t ≤ (z.2:Rat)*sq (Deterministic.positive t);grind
    · simp only [ite_true,decide_eq_false k,Bool.false_eq_true,ite_false]
      have := Rat.mul_nonneg pos hit
      refine ⟨_,expansion_zero ..,?_⟩
      change (z.2:Rat)*sq (Deterministic.positive t) ≤ 0;grind

end OnlineRTSP.HeadRule

