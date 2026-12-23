import Candidate.MarginalSuffix
import Candidate.ReadSequence
import Candidate.PricesCombine
namespace OnlineRTSP.Geo
open Network 
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}


def credited {A V : Type} [DecidableEq V] (label : A → V) (cost : A → Rat) (Y : List V)
    (a : A) := if label a∈Y then cost a else 0

theorem credit_total {D : Type} {label : D → V} {cost : D → Rat} {Y : List V}
    (a : ∀ i, 0≤cost i) (l : List D) :
    sumOn l (credited label cost Y)≤sumOn l cost := by
  apply sumOn_mono;intro i _
  rw [credited];split
  · exact Rat.le_refl
  · exact a _

theorem credit_insert {E : Type} {label : E → V} {cost : E → Rat}
    {Y : List V} {j : E} {l : List E}
    (a : ∀ i, 0≤cost i) (m : j∈l) (fresh : label j∉Y) :
    cost j+sumOn l (credited label cost Y) ≤ sumOn l (credited label cost (label j::Y)) := by
  let w := fun i => credited label cost (label j::Y) i-credited label cost Y i
  have pos (i) : 0≤w i := by
    have := a i;simp only [w,credited,List.mem_cons];grind
  have paid : w j=cost j := by unfold w;rw [credited,credited,ite_eq_left (List.mem_cons_self ..),ite_eq_right fresh];grind
  have e : w j≤sumOn l w := by
    have g := sub_cost w pos (List.singleton_sublist.mpr m)
    change w j+0≤_ at g;rw [Rat.add_zero] at g;exact g
  dsimp only [w] at e
  rw [sum_subtract] at e
  unfold w at paid
  grind

def available (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o x : V) (l positions : List V) :=
  sumOn (labelList se t) (credited (center d se t o) (upperBill d pool se s t o x l) positions)

theorem available_zero (d : Space V) (pool : List V) (se : List (Ball V))
    (s t : Stage V) (o x : V) (l positions : List V) :
    0≤available d pool se s t o x l positions := by
  apply nn_sum;intro a _
  unfold credited;split
  · exact upper_nonneg ..
  · exact Rat.le_refl

theorem avail_more (d : Space V) (pool : List V) (se : List (Ball V))
    (s t : Stage V) (o x : V) (l positions : List V) (u : V) :
    available d pool se s t o x l positions≤available d pool se s t o x l (u::positions) := by
  apply sumOn_mono;intro a _
  have := upper_nonneg d pool se s t o x l a
  simp only [credited,List.mem_cons];grind

theorem charge_one (h : Geometry d pool o se s t K) (full : ∀ v,v∈pool)
    (last : endpoint x l=o) (label : a∈labelList se t)
    (live : Tracks d pool se t o x l a targets)
    (fresh : center d se t o a ∉front) :
    Price.mu pool targets d + available d pool se s t o x l front ≤
      available d pool se s t o x l (center d se t o a::front) := by
  have st := h.inner_price full live.1 (full x) (fun _ _ => full _) last live.2.1 live.2.2
  rw [internal_identity] at st
  have v : Price.mu pool targets d ≤ upperBill d pool se s t o x l a := by
    rw [upperBill,allowance];grind
  exact Rat.le_trans (Rat.add_le_add_right.mpr v)
    (credit_insert (label:=center d se t o) (upper_nonneg d pool se s t o x l) label fresh)

end OnlineRTSP.Geo

