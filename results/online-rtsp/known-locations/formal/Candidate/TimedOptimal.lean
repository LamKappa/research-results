import Candidate.DatedWalk
namespace OnlineRTSP.Geo
open Network

variable {n : Nat}

def reveal (r : Calendar n) : Site n → Rat
  | none => 0
  | some i => r i

def atJob (d : Data n) (r : Calendar n) (x : Site n) (t : Rat) (i : Fin n) :=
  max (t+d.dist x (some i)) (r i)+d.work i

def times (d : Data n) (r : Calendar n) (x : Site n) (t : Rat) :
    List (Fin n) → List (Site n × Rat)
  | [] => []
  | i::l =>
    let y := atJob d r x t i
    (some i,y)::times d r (some i) y l

theorem order_times (d : Data n) (r : Calendar n) (x : Site n) (t : Rat) (l : List (Fin n)) :
    (times d r x t l).map Prod.fst=l.map some := by
  induction l generalizing x t with
  | nil => rfl
  | cons i l ih => simp only [times,List.map_cons,ih]

theorem follows_order (d : Data n) (r : Calendar n) (x : Site n) (t : Rat) (l : List (Fin n))
    (z : 0 ≤ t) :
    Follows (geometry d) (reveal r) ((x,t)::(times d r x t l++[(none,finish d r x t l)])) := by
  induction l generalizing x t with
  | nil =>
    have := d.nonneg x none
    exact ⟨Rat.le_refl,by simp only [finish,reveal];grind,trivial⟩
  | cons i l ih =>
    let y := atJob d r x t i
    have := d.nonneg x (some i)
    have := d.work_nonneg i
    have le : t+d.dist x (some i) ≤ y := by unfold y atJob;grind
    have rel : r i ≤ y := by unfold y atJob;grind
    have pos : 0≤y := by grind
    exact ⟨le,rel,ih _ _ pos⟩

def timetable (d : Data n) (r : Calendar n) := times d r none 0 (optimumOrder d r)

theorem dated_opt (d : Data n) (r : Calendar n) :
    Dated (geometry d) (reveal r) (sites n) none (OPT d r) (timetable d r) := by
  refine ⟨follows_order d r none 0 _ Rat.le_refl,rfl,?_⟩
  rw [timetable,order_times];exact ((optimum_full d r).map some).cons _

theorem dated_once (d : Data n) (r : Calendar n) :
    (none::(timetable d r).map Prod.fst).Nodup :=
  ((dated_opt d r).complete.nodup_iff).mpr (Bit.unique_sites _)

end OnlineRTSP.Geo
