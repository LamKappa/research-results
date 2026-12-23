import Candidate.FirstChoice
import Candidate.TravelReceipt
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {r' : V → Rat} {f0 : Drive.Stops V}


def visitAt (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (q : Rat) (a : Ball V) (r : V → Rat) (x : V) (time : Rat) : Drive.Move V :=
  let stage := playFirst d pool se s t o a r time q
  let base := spareFor d pool se t a q
  (base+overTime d x base stage.1,
    Drive.centerJob x r time++Drive.carry d x x time stage.1)

def stopAt (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (q : Rat) : Drive.Stops V := fun r x time =>
  ((house d se t x).map (fun a => visitAt d pool se s t o q a r x time)).getD
    (0,Drive.centerJob x r time)

omit [DecidableEq V] in
theorem flags (e : Drive.See r r' time) : laterThan r time=laterThan r' time := by
  funext x
  rw [laterThan,laterThan,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  have := e x time Rat.le_refl;grind

theorem fixed_play (e : Drive.See r r' time) (d : Space V) (pool : List V) (se : List (Ball V))
    (s t : Stage V) (o : V) (a : Ball V) (q : Rat) :
    playFirst d pool se s t o a r time q=playFirst d pool se s t o a r' time q := by
  have eq : readyNow d pool se t a r time=readyNow d pool se t a r' time := by
    rw [Bool.eq_iff_iff,ready_iff,ready_iff];simp only [fun z => e z time Rat.le_refl]
  unfold playFirst choiceAt;rw [eq,flags e]

theorem fixed_stop (e : Drive.See r r' time) (d : Space V) (pool : List V) (se : List (Ball V))
    (s t : Stage V) (o : V) (x : V) (q : Rat) :
    stopAt d pool se s t o q r x time=stopAt d pool se s t o q r' x time := by
  rw [stopAt,stopAt]
  cases house d se t x with
  | none => exact congrArg (Prod.mk _) (Drive.center_same Rat.le_refl e x)
  | some a =>
    change visitAt d pool se s t o q a r x time=visitAt d pool se s t o q a r' x time
    unfold visitAt;rw [fixed_play e,Drive.center_same Rat.le_refl e x]

theorem first_legal (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (hit : a ∈ labelList se t) (nn : 0 ≤ q) (r : V → Rat) (time : Rat) :
    Excursion.Duties (firstRing d pool se t o a) (laterThan r time)
      (playFirst d pool se s t o a r time q) := by
  dsimp only [playFirst]
  split
  · exact cover_when_ready h all hit (by assumption)
  · split
    · obtain ⟨_,jobs,sub,apart,_,high⟩ := ring_valid h all hit
      apply best_actual (eligible_at h hit jobs sub apart) all h.nd nn
      have := Rat.mul_le_mul_of_nonneg_right high nn
      unfold spareFor;grind
    · exact wait_legal ..

theorem stop_safe (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (_sub : H ⊆ backbone d pool se t o) (nn : 0 ≤ q) :
    Drive.HasStops d (stopAt d pool se s t o q) H := by
  refine ⟨?_,fun _ _ _ _ _ _ e => fixed_stop e ..⟩
  intro r x m time _
  dsimp only [stopAt]
  cases e : house d se t x with
  | none =>
    change Drive.Runs d r x time (Drive.centerJob x r time) x (time+0)
    rw [Rat.add_zero];exact Drive.center_run ..
  | some a =>
    have act := first_legal h all (h.assembly.coarse.ok.label e) nn r time
    have ride := Drive.carry_run x x d (r:=r) (t:=time)
      (l:=(playFirst d pool se s t o a r time q).1) (by
        intro y p
        have z := act.early y p
        unfold laterThan at z;grind)
    apply ((Drive.center_run d r x time).thenRun ride).finishes
    simp only [Option.map_some,Option.getD_some,visitAt,overTime];grind

end OnlineRTSP.Geo
