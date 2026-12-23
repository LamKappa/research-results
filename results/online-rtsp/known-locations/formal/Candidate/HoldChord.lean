import Candidate.FifthCurve
import Candidate.RefillAllowance
namespace OnlineRTSP.Listing
open Deterministic
variable {x y w z r a b k p q e d c : Rat} {f g : Rat → Rat}


def initialLoss (p X d : Rat) := d+loss 5 (p-d) X
def afterLoss (p X d : Rat) :=
  (1-d)*loss 5 ((p-d)/(1-d)) ((X-d)/(1-d))

def chordQuote (p X q w : Rat) :=
  let d := q*X
  let c := initialLoss p X d
  let b := afterLoss p X d
  p-b+(b-c)*(Refill.rate q*w/q)

def savedPart (X q w : Rat) := X*max 0 (q-Refill.rate q*w)

theorem at_start (p X d : Rat) :
    retainedValue p X d 0=p-initialLoss p X d := by
  have k := as_price p X d (by decide +kernel : (0:Rat) < 1-0)
  rw [k,perspective,initialLoss,show (1:Rat)-0=1 by decide +kernel]
  simp only [Rat.div_def,show (1:Rat)⁻¹=1 by decide +kernel,Rat.mul_one,Rat.one_mul,
    show 1-(1-X)=X by grind]
  grind

theorem at_end (p X : Rat) (small : d ≤ 1/2) :
    retainedValue p X d d=p-afterLoss p X d := by
  have h := Rat.div_mul_cancel (a:=p-d) (Rat.ne_of_gt (show 0<1-d by grind))
  rw [retainedValue,guarantee,Rat.mul_zero,afterLoss];grind

theorem scaled_down {E d X : Rat}
    (nn : 0 ≤ X) (cap : X ≤ 1) (lo : 0 ≤ d) (hi : d ≤ 1/2) (lt : d ≤ X)
    (u : 0 ≤ w) (v : w ≤ 1) (mult : E=w*d) :
    Mixture 1 (1-d) (1-E) w (1-X) := by
  have k := Rat.mul_le_mul_of_nonneg_right v lo
  refine ⟨by grind,by grind,by grind,u,v,by grind,by grind,by grind,by grind,?_⟩
  rw [mult];grind

theorem chord_le (p X d : Rat) {z t : Rat}
    (a : 0 ≤ X) (b : X ≤ 1) (lo : 0 ≤ d) (hi : d ≤ 1/2) (small : d ≤ X)
    (u : 0 ≤ t) (v : t ≤ 1) (mult : z=(1-t)*d) :
    p-afterLoss p X d+(afterLoss p X d-initialLoss p X d)*t ≤ retainedValue p X d z := by
  have m := scaled_down a b lo hi small (show 0 ≤ 1-t by grind) (by grind) mult
  have e := concave p X d z (1-t) m
  rw [at_start,at_end _ _ hi] at e;grind

theorem offer_chord (p X q w : Rat)
    (a : 0 ≤ X) (b : X ≤ 1) (pos : 0<q) (cap : q ≤ 1) (nn : 0 ≤ w)
    (small : q*X ≤ 1/2) (good : afterLoss p X (q*X) ≤ initialLoss p X (q*X)) :
    chordQuote p X q w ≤ retainedValue p X (q*X) (savedPart X q w) := by
  have u := Rat.le_of_lt pos
  let t := Refill.rate q*w/q
  have h : t*q=Refill.rate q*w := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have p0 := Rat.mul_nonneg (Refill.bounds u cap).1 nn
  have t0 : 0 ≤ t := by apply Rat.le_of_mul_le_mul_right _ pos;rw [Rat.zero_mul,h];exact p0
  have v := Rat.mul_le_mul_of_nonneg_right cap a
  by_cases inside : Refill.rate q*w ≤ q
  · have t1 : t ≤ 1 := by apply Rat.le_of_mul_le_mul_right _ pos;rw [Rat.one_mul,h];exact inside
    have z : savedPart X q w=(1-t)*(q*X) := by
      have y := congrArg (fun m => X*m) h
      unfold savedPart;rw [Rat.max_def];split <;> grind
    exact chord_le p X (q*X) a b (Rat.mul_nonneg u a) small (by grind) t0 t1 z
  · have t1 : 1 ≤ t := by apply Rat.le_of_mul_le_mul_right _ pos;rw [Rat.one_mul,h];grind
    have r := Rat.mul_le_mul_of_nonneg_right good (show 0 ≤ t-1 by grind)
    have z : savedPart X q w=0 := by
      unfold savedPart
      rw [show max 0 (q-Refill.rate q*w)=0 by grind,Rat.mul_zero]
    unfold chordQuote
    rw [z,at_start];unfold t at r;grind
end OnlineRTSP.Listing
