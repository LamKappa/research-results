import Candidate.PaidThreshold
import Candidate.PaidTrial
namespace OnlineRTSP.Advance
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}

def ideal (L q c : Rat) := L-q*L+c
def kept (L q c : Rat) := min L (ideal L q c)
def cut (L q c : Rat) := ideal L q c-kept L q c

structure Terms (L q c : Rat) : Prop where
  price : 0≤L
  share : 0≤q
  unit : q≤1
  cost : 0≤c

theorem Terms.limits (t : Terms L q c) :
    0≤q*L ∧ q*L≤L ∧ 0≤kept L q c ∧ kept L q c≤L ∧
    L≤q*L+kept L q c ∧ 0≤cut L q c := by
  have := Rat.mul_nonneg t.share t.price
  have := Rat.mul_le_mul_of_nonneg_right t.unit t.price
  have := t.cost
  unfold cut kept ideal;grind

theorem max_share (a : 0≤q) (b : q≤1) : 3/2*q≤Refill.rate q := by
  unfold Refill.rate;grind

theorem costly (t : Terms L q c) (p : ¬q*L≤c)
    (upper : Refill.rate q*min W (2*L/3)≤c) : Refill.rate q*W≤c := by
  have e := Rat.mul_le_mul_of_nonneg_right (max_share t.share t.unit) t.price
  by_cases v : W≤2*L/3
  · rw [Rat.min_def,ite_eq_left v] at upper;exact upper
  · rw [Rat.min_def,ite_eq_right v] at upper;grind

def advertised (d : Space V) (pool : List V) (o : V) (l : List V) (r : V→Rat)
    (stamp q c : Rat) (plan : Option (List V×List V)) :=
  let L := via d o o l
  if q*L≤c then ([],l) else
    match plan with
    | none => Refill.fixedPlan d pool o l (Refill.cheaper q) q r stamp
    | some u => u

structure Accepted (d : Space V) (pool vs : List V) (o : V) (left : List V) (r : V→Rat)
    (stamp q c : Rat) (plan : Option (List V×List V)) : Prop where
  valid : Terms (via d o o left) q c
  offer : match plan with
    | none => Refill.rate q*min (Refill.quote d pool o left r stamp) (2*via d o o left/3)≤c
    | some v => Excursion.Duties left (Geo.laterThan r stamp) v ∧
                Geo.trialLoss d o left q v≤c

structure Bound (d : Space V) (vs : List V) (o : V) (left : List V) (r : V→Rat)
    (stamp q c : Rat) (v : List V×List V) : Prop where
  valid : Terms (via d o o left) q c
  cases : Excursion.Duties left (Geo.laterThan r stamp) v
  price : Excursion.outlay d o (q*via d o o left) v≤
    kept (via d o o left) q c+4*Geo.diameter d vs

omit [DecidableEq V] in
theorem wait (h : Terms (via d o o left) q c) (d0 : q*via d o o left≤c)
    (vs : List V) (r : V→Rat) (stamp : Rat) :
    Bound d vs o left r stamp q c ([],left) := by
  refine ⟨h,Geo.wait_legal ..,?_⟩
  have := Geo.diameter_nonneg d vs
  have := h.limits.1
  simp only [Excursion.outlay,via_nil,d.diag]
  unfold kept ideal;grind

theorem Accepted.spend (a : Accepted d pool vs o left r time q c plan)
    (m : Refill.Standing pool vs left o) :
    Bound d vs o left r time q c (advertised d pool o left r time q c plan) := by
  obtain ⟨t,p⟩ := a
  by_cases h : q*via d o o left≤c
  · simp only [advertised,ite_eq_left h];exact wait t h vs r time
  · simp only [advertised,ite_eq_right h]
    cases plan with
    | none =>
      have z := m.turn d (Refill.cheaper q) t.share t.unit r time
      refine ⟨t,z.authorized m.full,?_⟩
      have w := (z.excess (m.survey r time) t.share t.unit (via d o o left)).2.2
      have u := costly t h p
      have eq := (m.measured d r time).2
      rw [Refill.minimum,show Refill.gap (via d o o left) (via d o o left)=0 by
        unfold Refill.gap;grind] at w
      unfold Refill.quote at u eq
      unfold kept ideal
      dsimp only;grind
    | some a =>
      refine ⟨t,p.1,?_⟩
      have v : Geo.trialLoss d o left q a≤c := p.2
      rw [Geo.trialLoss] at v
      rw [Rat.mul_comm (via d o o left) q] at v
      have := Geo.diameter_nonneg d vs
      unfold kept ideal
      dsimp only;grind

end OnlineRTSP.Advance

