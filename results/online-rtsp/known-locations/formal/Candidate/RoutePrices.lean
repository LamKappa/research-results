import Candidate.Requirements
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}


variable {P : Rules V}

def distance (d : Space V) (a : Arc V) := fare d a.2
def exactFare (d : Space V) (c : Color) (a : Arc V) := if a.1=c then distance d a else 0
def work (d : Space V) (w : Series V) := sumOn (roads w) (distance d)
def toll (d : Space V) (c : Color) (w : Series V) := sumOn (roads w) (exactFare d c)
def ticks (P : Rules V) (c : Color) (a : Arc V) :=
  ((exactFare P.space c a/P.grid).ceil).toNat
def units (P : Rules V) (c : Color) (w : Series V) := totalBits (ticks P c) (roads w)
def rounded (P : Rules V) (c : Color) (w : Series V) := (units P c w:Rat)*P.grid

theorem nonneg (d : Space V) (a : Arc V) : 0 ≤ distance d a := d.pos ..
theorem fare_nn (d : Space V) (b : Color) (a : Arc V) : 0 ≤ exactFare d b a := by
  unfold exactFare;split
  · exact nonneg ..
  · exact Rat.le_refl

theorem threshold (x h : Rat) (p : 0<h) (a : 0≤x) :
    x ≤ (((x/h).ceil.toNat:Nat):Rat)*h ∧ (((x/h).ceil.toNat:Nat):Rat)*h ≤ x+h := by
  have u : 0 ≤ x/h := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.zero_mul];exact a
  have t := Rat.le_ceil (x:=x/h)
  have g : 0 ≤ (x/h).ceil := Rat.intCast_nonneg.mp (Rat.le_trans u t)
  rw [←Rat.intCast_natCast,Int.toNat_of_nonneg g]
  have r : (x/h).ceil ≤ (x/h).floor+1 :=
    Rat.ceil_le_iff.mpr (Rat.le_of_lt (Rat.lt_floor_add_one _))
  have m := Rat.intCast_le_intCast.mpr r
  rw [Rat.intCast_add,Rat.intCast_one] at m
  have := Rat.floor_le (x/h)
  have lo := Rat.mul_le_mul_of_nonneg_right t (Rat.le_of_lt p)
  have hi := Rat.mul_le_mul_of_nonneg_right
    (show ((x/h).ceil:Rat) ≤ x/h+1 by grind) (Rat.le_of_lt p)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at lo
  rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt p)] at hi;grind

theorem rounded_form (P : Rules V) (z : Color) (w : Series V) :
    rounded P z w=sumOn (roads w) (fun a => (ticks P z a:Rat)*P.grid) := by
  rw [rounded,units,←Join.cost_count,←sum_scale];rfl

theorem round_limits (w : Series V) (p : 0<P.grid) (z : Color) :
    toll P.space z w ≤ rounded P z w ∧
    rounded P z w ≤ toll P.space z w+(roads w).length*P.grid := by
  rw [rounded_form,toll]
  have h a := threshold _ _ p (fare_nn P.space z a)
  constructor
  · exact sumOn_mono _ (fun i _ => (h i).1)
  · rw [←sumOn_constant,←sumOn_add]
    exact sumOn_mono _ (fun i _ => (h i).2)

theorem split_fare (d : Space V) (w : Series V) :
    work d w=toll d true w+toll d false w := by
  rw [work,toll,toll,←sumOn_add]
  apply sumOn_congr;intro a _
  cases u : a.1 <;> simp [exactFare,u,Rat.zero_add,Rat.add_zero]

theorem work_nn (d : Space V) (w : Series V) : 0 ≤ work d w := nn_sum (fun _ _ => nonneg ..)

theorem Weave.total (h : Weave u v w e) (d : Space V) :
    work d w=sumOn e (distance d)+(work d u+work d v) := by
  rw [work,sum_perm h.edges,sum_append,sum_append];rfl

theorem Weave.line (h : Weave u v w e) (d : Space V) (z : Color) :
    toll d z w=sumOn e (exactFare d z)+(toll d z u+toll d z v) := by
  rw [toll,sum_perm h.edges,sum_append,sum_append];rfl

theorem Weave.billed (h : Weave u v w e) (P : Rules V) (z : Color) :
    rounded P z w=sumOn e (fun a => (ticks P z a:Rat)*P.grid) + (rounded P z u+rounded P z v) := by
  rw [rounded_form,rounded_form,rounded_form,sum_perm h.edges,sum_append,sum_append]

theorem Weave.positions (h : Weave u v w e) :
    (placements w).length=(placements u).length+(placements v).length :=
  h.items.length_eq.trans (List.length_append ..)

theorem Restricts.cheaper (h : Restricts c w u) (d : Space V) :
    work d u ≤ work d w := by
  unfold work
  rw [←sum_perm h.road]
  exact sub_cost _ (fun _ => nonneg ..) List.filter_sublist

end OnlineRTSP.Route
