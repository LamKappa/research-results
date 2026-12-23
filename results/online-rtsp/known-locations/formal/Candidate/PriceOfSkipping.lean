import Candidate.SweepTotals
import Candidate.ClockReturn
namespace OnlineRTSP.Deterministic
open Geo

variable {p : Launch} {C e I Y fee u v z s cut start : Rat}

def Opportunity (p : Launch) (u v z C : Rat) :=
  if p.cell.target.price=0 then
    p.a=0 ∨ (v=0 ∧ z=p.y)
  else
    let r := penalty p.cell.target
    p.y=0 ∧ 3/2<r ∧ z+r*v ≤ p.x ∧ z ≤ r*u+Route.trackSlack*C

theorem wing_eq (p : Launch) :
    p.c=p.a*(1-p.B-3/2*p.a-boost p.cell.target*p.x-p.y) := rfl

theorem zero_branch {a B x y : Rat} (lo : 0 ≤ a) (mass : 0 ≤ u)
    (condition : a=0 ∨ (v=0 ∧ z=y)) :
    a*(1-B-3/2*a-1*x-y) ≤ a*(1-B-x-3/2*a)-a*tollPart a u v z := by
  have := Rat.mul_nonneg lo mass
  unfold tollPart
  rcases condition with zero|⟨e,j⟩
  · rw [zero];grind
  · rw [e,j];grind

theorem positive_branch {a B x rate A : Rat}
    (cost : a*tollPart a u v z ≤ a*((1-3/2*a)*x/rate)+
      a*(rate-3/2+3/2*a)/(1-3/2*a)*A+fee) :
    a*(1-B-3/2*a-(1+(1-3/2*a)/rate)*x-0)-
      a*(rate-3/2+3/2*a)/(1-3/2*a)*A ≤ a*(1-B-x-3/2*a)-a*tollPart a u v z+fee := by
  simp only [Rat.div_def] at cost ⊢
  grind

theorem value_credit (pos : 0 ≤ C) (lo : 0 ≤ p.a) (hi : p.a ≤ 1/5)
    (mass : 0 ≤ u) (gain : (1-3/2*p.a)*u ≤ p.excess) (trade : Opportunity p u v z C) :
    p.c-p.k*p.excess ≤
      p.a*(1-p.B-p.x-3/2*p.a)-p.a*tollPart p.a u v z+errorLimit C := by
  rw [wing_eq,Launch.k,boost,kappa]
  unfold Opportunity at trade
  by_cases m : p.cell.target.price=0
  · rw [ite_eq_left m] at trade
    rw [ite_eq_left m,ite_eq_left m,Rat.zero_mul]
    have := error_nn pos
    have := zero_branch (x:=p.x) (B:=p.B) lo mass trade
    grind
  · rw [ite_eq_right m] at trade
    obtain ⟨y,price,miss,lim⟩ := trade
    rw [ite_eq_right m,ite_eq_right m,y]
    exact positive_branch (charge_optional pos lo hi price gain miss lim)

theorem paid_first_turn (pos : 0 ≤ C) (lo : 0 ≤ p.a) (hi : p.a ≤ 1/5)
    (pay : SweepTotals p.a p.excess p.work u v I Y C)
    (early : I ≤ 1+delta C p.x-e+4*tau*C)
    (late : p.a*Y ≤ p.a*(1+p.x+delta C p.x-start-cut+8*tau*C))
    (departure : start=1-p.B-s-3/2*p.a*(1-v)) (saved : z=s-cut)
    (mass : 0 ≤ u) (trade : Opportunity p u v z C) :
    FirstTour p (delta C p.x) (errorLimit C) e := by
  have u := first_relax lo hi pos early late pay.total departure saved
  have v := value_credit pos lo hi mass pay.gain trade
  have := error_nn pos
  unfold FirstTour Launch.L;grind

end OnlineRTSP.Deterministic
