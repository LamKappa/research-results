import Candidate.Homothety
import Candidate.RealSteps
namespace OnlineRTSP.Dilation
open Network Geo
variable {V : Type} [DecidableEq V] {d d' : Network.Space V} {se : List (Geo.Ball V)}
    {s t : Geo.Stage V} {a b c : Geo.Ball V} {pool L : List V}
    {o x y : V} {k u v w K : Rat}


variable {n : Nat} {data : Data n}

def convert (k : Rat) (pos : 0<k) (d : Data n) : Data n where
  dist := fun x y => k*d.dist x y
  work := fun i => k*d.work i
  diag := fun x => by rw [d.diag,Rat.mul_zero]
  symm := fun x y => by rw [d.symm x y]
  nonneg := fun x y => Rat.mul_nonneg (Rat.le_of_lt pos) (d.nonneg x y)
  tri := fun x y z => by
    rw [←Rat.mul_add];exact Rat.mul_le_mul_of_nonneg_left (d.tri ..) (Rat.le_of_lt pos)
  work_nonneg := fun i => Rat.mul_nonneg (Rat.le_of_lt pos) (d.work_nonneg i)

def changeClock {V : Type} (k : Rat) (π : V→Rat) := fun x => k*π x

theorem scales (d : Data n) (pos : 0<k) :
    Factor k (Network.geometry d) (Network.geometry (convert k pos d)) := ⟨pos,fun _ _ => rfl⟩

theorem remains_strict (h : Strict data) (pos : 0<k) : Strict (convert k pos data) := by
  intro x y v
  change k*data.dist x y=0 at v
  exact h _ _ (Rat.le_antisymm (Rat.le_of_mul_le_mul_left
    (by rw [v,Rat.mul_zero];exact Rat.le_refl) pos) (data.nonneg ..))

theorem stays_empty (h : ZeroWork data) (pos : 0<k) : ZeroWork (convert k pos data) := by
  intro i;dsimp only [convert];rw [h,Rat.mul_zero]

theorem reveal_commutes (k : Rat) (r : Calendar n) :
    reveal (changeClock k r)=changeClock k (reveal r) := by
  funext x;cases x <;> simp [reveal,changeClock]

theorem move_max (h : 0<k) (x y : Rat) :
    max (k*x) (k*y)=k*max x y := by
  rw [Rat.max_def,Rat.max_def];by_cases e : x≤y
  · simp only [ite_eq_left e,ite_eq_left ((cancel_pos h).mpr e)]
  · simp only [ite_eq_right e,ite_eq_right (mt (cancel_pos h).mp e)]

theorem cost_scales (d : Data n) (pos : 0<k) (r : Calendar n)
    (x : Site n) (B : Rat) (l : List (Fin n)) :
    finish (convert k pos d) (changeClock k r) x (k*B) l=k*finish d r x B l := by
  induction l generalizing x B with
  | nil => simp only [finish,convert,Rat.mul_add]
  | cons i l ih =>
    rw [finish,finish]
    have eq : max (k*B+(convert k pos d).dist x (some i)) (changeClock k r i)+
        (convert k pos d).work i=k*(max (B+d.dist x (some i)) (r i)+d.work i) := by
      dsimp only [convert,changeClock];rw [←Rat.mul_add,move_max pos,←Rat.mul_add]
    rw [eq,ih]

theorem optimum_scales (d : Data n) (pos : 0<k) (r : Calendar n) :
    OPT (convert k pos d) (changeClock k r)=k*OPT d r := by
  let d' := convert k pos d
  let r' := changeClock k r
  have e (l : List (Fin n)) : finish d' r' none 0 l=k*finish d r none 0 l := by
    simpa only [Rat.mul_zero] using cost_scales d pos r none 0 l
  refine Rat.le_antisymm ?_ ?_
  · exact Rat.le_trans (OPT_le_order d' r' (optimum_full d r)) (by rw [e];exact Rat.le_refl)
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      (OPT_le_order d r (optimum_full d' r')) (Rat.le_of_lt pos)) (by rw [←e];exact Rat.le_refl)

end OnlineRTSP.Dilation

