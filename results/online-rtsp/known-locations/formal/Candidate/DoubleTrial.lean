import Candidate.HeadState
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}

def arcShare (p X G : Rat) := step p X/(X-G)
def stepFee (R p X G W : Rat) := increase (step p X) (X-G) (price R X G W)*R

def segment (d : Space Y0) (pool : List Y0) (o : Y0) (π : Y0 → Rat) (left : List Y0)
    (time R p X G : Rat) : Refill.Episode Y0 :=
  let W := Refill.quote d pool o left π time
  let trial := Refill.fixedPlan d pool o left false (arcShare p X G) π time
  Refill.perform d o time (sliceTime R p X) (if 0<stepFee R p X G W then trial else ([],left))

theorem arc_time (a : Rejected p X k G w) (stop : k<192) (R : Rat) :
    let q := arcShare p X G
    0≤q ∧ q≤1 ∧ q*(X-G)=step p X ∧ q*unpaidMass R X G=sliceTime R p X := by
  have d0 := a.slice_pos
  have v := (a.early stop).1
  have pos : 0<X-G := by grind
  have e : arcShare p X G*(X-G)=step p X := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  refine ⟨Rat.le_of_mul_le_mul_right ?_ pos,Rat.le_of_mul_le_mul_right ?_ pos,e,?_⟩
  · rw [Rat.zero_mul,e];exact Rat.le_of_lt d0
  · rw [Rat.one_mul,e];exact v
  · rw [unpaidMass,←Rat.mul_assoc,e,sliceTime]

theorem double_work (h : Phase R p X G k) (n : 0≤W) :
    stepFee R p X G W=max 0 (sliceTime R p X-2*arcShare p X G*min W (unpaidMass R X G)) := by
  have u := h.observe n
  have w : 2*step p X*price R X G W/(X-G)=2*arcShare p X G*price R X G W := by
    unfold arcShare;rw [Rat.div_def,Rat.div_def];grind
  have scale := congrArg (fun x => 2*arcShare p X G*x) u.2
  unfold stepFee increase sliceTime
  rw [w]
  have pos := Rat.le_of_lt h.base
  have paid := Rat.mul_le_mul_of_nonneg_right
    (show 0≤max 0 (step p X-2*arcShare p X G*price R X G W) by grind) pos
  by_cases v : 0≤step p X-2*arcShare p X G*price R X G W
  · rw [show max 0 (step p X-2*arcShare p X G*price R X G W)=
      step p X-2*arcShare p X G*price R X G W by grind] at paid ⊢
    grind
  · have := Rat.mul_le_mul_of_nonneg_right
      (show step p X-2*arcShare p X G*price R X G W≤0 by grind) pos
    rw [show max 0 (step p X-2*arcShare p X G*price R X G W)=0 by grind]
    grind

theorem arc_payment (h : Phase R p X G k) (a : Rejected p X k G (price R X G W))
    (stop : k<192) (n : 0≤W) (gain : 0<stepFee R p X G W) :
    stepFee R p X G W=sliceTime R p X-2*arcShare p X G*W := by
  have b := (arc_time a stop R).2.2.2
  have f := double_work h n
  have v := Rat.mul_pos a.slice_pos h.base
  unfold sliceTime at *
  by_cases e : W≤unpaidMass R X G
  · rw [show min W (unpaidMass R X G)=W by grind] at f;grind
  · rw [show min W (unpaidMass R X G)=unpaidMass R X G by grind] at f;grind

structure Tried {V : Type} (d : Space V) (vs : List V) (o : V) (left : List V)
    (π : V → Rat) (time R p X G w : Rat) (z : Refill.Episode V) : Prop where
  played : Refill.Closed d o left π time z
  full : time+sliceTime R p X≤z.1
  charged : z.1-(time+sliceTime R p X)+
      Refill.gap (via d o o z.2.2) (unpaidMass R X (next p X G w)) ≤
    Refill.gap (via d o o left) (unpaidMass R X G)+4*Geo.diameter d vs

theorem remains (x y p a R : Rat) :
    unpaidMass R x (next p x y a)=unpaidMass R x y-increase (step p x) (x-y) a*R := by
  unfold unpaidMass next;grind

end OnlineRTSP.HeadRule

