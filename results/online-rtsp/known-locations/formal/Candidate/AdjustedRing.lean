import Candidate.ReadSequence
namespace OnlineRTSP.Refill
variable {e P q B W w u z A : Rat}

def ratioStart (P q w : Rat) := (q-(1-P))/(P+2*(1-P)*w)
def following (z B W : Rat) := (1-z)*B+2*z*min W B

theorem pow_ratio (e0 : 0 ≤ e) (small : e < 1) (n : Nat) : 0 < (1-e)^n ∧ (1-e)^n ≤ 1 := by
  have pp : 0 < 1-e := by grind
  refine ⟨Rat.pow_pos pp,?_⟩
  induction n with
  | zero => rw [Rat.pow_zero];exact Rat.le_refl
  | succ n ih =>
    have := Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt pp)
    rw [Rat.pow_succ];grind

theorem ratio_ceiling (p0 : 0 < P) (p1 : P ≤ 1) (later : 1-P ≤ q) (q1 : q ≤ 1)
    (nw : 0 ≤ w) :
    let z := ratioStart P q w
    0 ≤ z ∧ z ≤ q ∧ z*(P+2*(1-P)*w)=q-(1-P) := by
  let d := P+2*(1-P)*w
  have h := Rat.mul_nonneg (show 0 ≤ 2*(1-P) by grind) nw
  have pos : 0<d := by unfold d;grind
  have eq : ratioStart P q w*d=q-(1-P) :=
    Rat.div_mul_cancel (a:=q-(1-P)) (Rat.ne_of_gt pos)
  refine ⟨?_,?_,eq⟩
  · apply Rat.le_of_mul_le_mul_right _ pos;rw [Rat.zero_mul,eq];grind
  · have uu := Rat.mul_nonneg (show 0 ≤ 1-q by grind) (show 0 ≤ 1-P by grind)
    have dd := Rat.mul_nonneg (show 0 ≤ q by grind)
      (show 0 ≤ d-P by unfold d;grind)
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [eq];grind

theorem measured_ratio (base : 0 < B) (nw : 0 ≤ W) :
    0 ≤ min W B/B ∧ min W B/B ≤ 1 ∧ (min W B/B)*B=min W B := by
  have eq := Rat.div_mul_cancel (a:=min W B) (Rat.ne_of_gt base)
  refine ⟨?_,?_,eq⟩
  · apply Rat.le_of_mul_le_mul_right _ base;rw [Rat.zero_mul,eq];grind
  · apply Rat.le_of_mul_le_mul_right _ base;rw [Rat.one_mul,eq];grind

theorem restore_identity (base : 0 < B) (nw : 0 ≤ W) (p0 : 0<P) (p1 : P ≤ 1)
    (later : 1-P ≤ q) (q1 : q ≤ 1) :
    let z := ratioStart P q (min W B/B)
    let next := following z B W
    0 ≤ z ∧ z ≤ q ∧ 0 ≤ next ∧
    z*B+(next-P*next)=q*B ∧ P*next=(1-q)*B+2*z*min W B := by
  let w := min W B/B
  let z := ratioStart P q w
  obtain ⟨nn,_,hit⟩ := measured_ratio base nw
  obtain ⟨a,b,c⟩ := ratio_ceiling p0 p1 later q1 nn
  change 0 ≤ z at a
  change z ≤ q at b
  have pos := Rat.mul_nonneg (show 0 ≤ 1-z by grind) (Rat.le_of_lt base)
  have nonneg := Rat.mul_nonneg (show 0 ≤ 2*z by grind) (show 0 ≤ min W B by grind)
  have eq : z*(P+2*(1-P)*w)*B=(q-(1-P))*B :=
    congrArg (fun x => x*B) c
  change w*B=min W B at hit
  refine ⟨a,b,?_,?_⟩
  · change 0 ≤ following z B W;unfold following;grind
  · change z*B+(following z B W-P*following z B W)=q*B ∧
      P*following z B W=(1-q)*B+2*z*min W B
    unfold following
    conv at eq =>
      lhs;rw [Rat.mul_assoc,Rat.add_mul,Rat.mul_assoc (2*(1-P)) w B,hit]
    grind

end OnlineRTSP.Refill
