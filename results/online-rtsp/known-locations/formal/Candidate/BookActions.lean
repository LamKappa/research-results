import Candidate.AcceptBefore
namespace OnlineRTSP.Advance
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}

theorem old
    (t : Terms (via d o o left) q c) (h : min (Refill.quote d pool o left r time)
      (2*via d o o left/3)≤a) (rate : Refill.rate q*a≤c) :
    Accepted d pool vs o left r time q c none := by
  exact ⟨t,Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (Refill.bounds t.share t.unit).1) rate⟩

def sample (d : Space V) (pool : List V) (o : V) (left : List V)
    (r : V→Rat) (time now : Rat) :=
  if Refill.quote d pool o left r now≤Refill.quote d pool o left r time then now else time

theorem sample_paid (t : Terms (via d o o left) q c)
    (h : min (Refill.quote d pool o left r time) (2*via d o o left/3)≤a)
    (rate : Refill.rate q*min a (Refill.quote d pool o left r now)≤c) :
    Accepted d pool vs o left r (sample d pool o left r time now) q c none := by
  have k : min (Refill.quote d pool o left r (sample d pool o left r time now)) (2*via d o o left/3)
    ≤min a (Refill.quote d pool o left r now) := by
    unfold sample;split <;> grind
  exact ⟨t,Rat.le_trans (Rat.mul_le_mul_of_nonneg_left k (Refill.bounds t.share t.unit).1) rate⟩

theorem sample_before (d : Space V) (pool : List V) (o : V) (left : List V)
    (r : V→Rat) (p : time≤now) :
    sample d pool o left r time now≤now := by unfold sample;split <;> grind

theorem from_sale {sale : Geo.Sale V} (t : Terms (via d o o left) q c)
    (p : Geo.Paid d o left (Geo.laterThan r time) q sale) (cap : sale.1≤c) :
    Accepted d pool vs o left r time q c (some sale.2) :=
  ⟨t,p.performed,by rw [←p.real];exact cap⟩

omit [DecidableEq V] in
theorem forecast (price : a≤2*via d o o left/3) (cap : via d o o left≤3/2*W) :
    Refill.rate 1*a≤W/2+a := by
  rw [show Refill.rate 1=3/2 by decide +kernel];grind

theorem not_on_path (h : Terms L q c) (missing : a=2*L/3)
    (cost : Refill.rate q*a≤c) : q*L≤c := by
  have k := Rat.mul_le_mul_of_nonneg_right (max_share h.share h.unit) h.price
  rw [missing] at cost;grind

theorem no_leg (h : Terms L q c) (cap : L≤3/2*W) (active : Z≥0)
    (cost : q*(W/2+2*L/3)+(1-q)*Z≤c) : q*L≤c := by
  have k := Rat.mul_le_mul_of_nonneg_left cap h.share
  have u := Rat.mul_nonneg (show 0≤1-q by have := h.unit;grind) active
  grind

theorem known_choice (seen : Drive.See r r' time) (d : Space V) (pool : List V)
    (o : V) (left : List V) (q c : Rat) (plan : Option (List V×List V)) :
    advertised d pool o left r time q c plan=advertised d pool o left r' time q c plan := by
  cases plan <;> simp [advertised,Refill.plan_same seen]

end OnlineRTSP.Advance

