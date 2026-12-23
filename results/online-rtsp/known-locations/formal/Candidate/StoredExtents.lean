import Candidate.BookActions
import Candidate.ServiceShape
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}

abbrev Lot := Rat × Rat × Rat × Bool

namespace Lot
def before (p : Lot) := p.1
def rate (p : Lot) := p.2.1
def loss (p : Lot) := p.2.2.1
def listed (p : Lot) := p.2.2.2
def bid (p : Lot) := p.rate*p.before
def full (p : Lot) := ideal p.before p.rate p.loss
def capped (p : Lot) := kept p.before p.rate p.loss
def initial (p : Lot) := if p.listed then p.full else 0
def saving (p : Lot) := if p.listed then p.full-p.capped else 0
def used (p : Lot) (over : Rat) := if p.listed then min p.capped over else 0
def assigned (p : Lot) (over : Rat) := p.initial-p.saving-p.used over
def errorTime (p : Lot) (over : Rat) := over-p.used over
def Valid (p : Lot) := Terms p.before p.rate p.loss

variable {z : Lot}

theorem legal (p : Valid z) (extra : 0≤w) :
    0≤z.bid ∧ 0≤z.capped ∧ z.before≤z.bid+z.capped ∧ 0≤z.saving ∧ 0≤z.used w ∧
    0≤z.errorTime w ∧ 0≤z.assigned w ∧ z.assigned w≤z.before := by
  obtain ⟨l,_,a,b,c,h⟩ := Terms.limits p
  have t : z.capped≤z.full := by unfold cut at h;change 0≤z.full-z.capped at h;grind
  have u : 0≤z.before := p.price
  change 0≤z.capped at a
  change z.capped≤z.before at b
  refine ⟨l,a,c,?_⟩
  unfold errorTime assigned saving initial used
  cases z.listed <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem cleared (z : Lot) : z.assigned z.capped=0 := by
  unfold assigned initial used saving
  split <;> grind

theorem assigned_to (z : Lot) (v : Rat) (e : z.listed=false) : z.assigned v=0 := by
  simp [assigned,initial,used,saving,e];grind

theorem nominal (z : Lot) : z.full=z.before-z.bid+z.loss := rfl

theorem stops (p : Valid z) (E : 0≤w) (_v : 0≤R) (d : 0≤D)
    (cost : w+R≤z.capped+4*D) :
    z.assigned w+z.errorTime w+
      (if 0<z.assigned w then 20000000000000000*D+3*Refill.gap R (z.assigned w) else R)
        ≤ z.full-z.saving-z.used w+1000000000000000000*D := by
  have cap : z.capped≤z.full := by unfold capped kept;change min _ z.full≤_;grind
  have u := legal p E
  unfold assigned initial errorTime used saving Refill.gap
  cases z.listed <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem error_zero (p : Valid z) (E : 0≤w) (v : 0≤R) (d : 0≤D)
    (cost : w+R≤z.capped+4*D) :
    z.assigned w+z.errorTime w ≤ z.full-z.saving-z.used w+1000000000000000000*D := by
  have q := stops p E v d cost
  unfold Refill.gap at q;split at q <;> grind

end Lot

omit [DecidableEq V] in
theorem local_leak (vs : List V) (d : Space V) (x : V) (left : List V) (a : Rat) (b : Bool) :
    Listing.leak d vs (x,left,a,b) ≤
    (if 0<a then 20000000000000000*Geo.diameter d vs+3*Refill.gap (via d x x left) a
      else via d x x left) := by
  have h : 12*((holdLimit-0:Nat):Rat)+132≤20000000000000000 := by decide +kernel
  have z := Rat.mul_le_mul_of_nonneg_right h (Geo.diameter_nonneg d vs)
  simp only [leak,Listing.extra,floatBudget];split <;> grind

end OnlineRTSP.Advance

