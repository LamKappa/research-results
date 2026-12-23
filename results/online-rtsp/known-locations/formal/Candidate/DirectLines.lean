import Candidate.CommonScale
import Candidate.LongEnding
namespace OnlineRTSP.Controller
open Network Geo Dilation
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

variable {m : MapData n} {g : Enclose.Book}

def long (J : Nat) (g : Enclose.Book) : Plan 0 := fun {n} m _ r =>
  longResult g (geometry m.data) (sites n) m.balls m.stop none m.line J (reveal r)

def wide : Plan 256 := fun m _ r => m.waitAll (reveal r)

theorem UnitInput.long (v : UnitInput m J) (f : Enclose.ClosedBook g) (big : 45/100≤m.routeCost) :
    Point (Controller.long J g) m (219/100) := by
  have h := v.proper.geom
  have a := v.proper.near
  have strict : ∀ x y,(geometry m.data).d x y=0 → x=y := v.strict
  have p (r : Calendar n) := full_price_long f h all_sites strict (dated_opt m.data r) a v.unit big
  have b := HeadRule.final_release f strict (h.long_support all_sites a).1.ok none none
    longClock longCash false J (longOptions none m.line)
  exact ⟨⟨fun _ _ _ _ _ _ seen => b _ _ _ (Drive.observance seen),
    fun _ r _ => ⟨(p r).1,(p r).2.1⟩⟩, fun r _ _ => (p r).2.2⟩

theorem UnitInput.wide (v : UnitInput m J) (big : 3≤m.routeCost) :
    Average Controller.wide m (213/100) := by
  have z : 3*m.price≤m.routeCost := by rw [v.unit,Rat.mul_one];exact big
  have p (r : Calendar n) := static_long v.proper.geom all_sites
    (dated_opt m.data r) v.proper.near z
  exact ⟨⟨fun _ _ _ _ _ _ seen => m.wait_known _ _ _ (Drive.observance seen),
    fun _ r _ => ⟨(p r).1,(p r).2.1⟩⟩,fun r _ => mean_bounded (fun _ => (p r).2.2)⟩

end OnlineRTSP.Controller

