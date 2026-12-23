import Candidate.Retention
import Candidate.OnlineDrive
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}

variable {r' : V → Rat} {t u : Rat}

abbrev Episode (V : Type) := Rat × Drive.Script V × List V

def perform (d : Space V) (o : V) (time spend : Rat) (plan : List V × List V) : Episode V :=
  (time+spend+gap (via d o o plan.1) spend,Drive.carry d o o time plan.1,plan.2)

def Closed (d : Space V) (o : V) (left : List V) (r : V → Rat) (time : Rat)
    (result : Episode V) : Prop :=
  Drive.Runs d r o time result.2.1 o result.1 ∧
  (Drive.done result.2.1++result.2.2).Perm left

omit [DecidableEq V] in
theorem play (d : Space V) (o : V) (spend : Rat)
    (live : Excursion.Duties left (Geo.laterThan r time) plan) :
    Closed d o left r time (perform d o time spend plan) := by
  have f := Drive.carry_run o o d (r:=r) (l:=plan.1) (t:=time) (by
    intro x m
    have := live.early x m;unfold Geo.laterThan at this;grind)
  refine ⟨f.finishes ?_,?_⟩
  · dsimp only [perform,gap];grind
  · dsimp only [perform];rw [Drive.carry_done];exact live.partition

omit [DecidableEq V] in
theorem travel_cost (d : Space V) (o : V) (time spend : Rat) (plan : List V × List V) :
    let a := perform d o time spend plan
    a.1-(time+spend)+via d o o a.2.2=Excursion.outlay d o spend plan := by
  dsimp only [perform,gap,Excursion.outlay];grind

theorem quoted_same (seen : Drive.See r r' time) (d : Space V) (pool : List V) (o : V)
    (left : List V) :
    quote d pool o left r time=quote d pool o left r' time := by
  have e (x) : time<r x ↔ time<r' x := by have := seen x _ Rat.le_refl;grind
  unfold quote;rw [same_inspect e]

theorem plan_same (seen : Drive.See r r' time) (d : Space V) (pool : List V) (o : V)
    (left : List V) (kind : Bool) (q : Rat) :
    fixedPlan d pool o left kind q r time=fixedPlan d pool o left kind q r' time := by
  have e (x) : time<r x ↔ time<r' x := by have := seen x _ Rat.le_refl;grind
  unfold fixedPlan;rw [same_inspect e]

theorem stay_same (seen : Drive.See r r' time) (d : Space V) (pool : List V) (o : V)
    (left : List V) (q B : Rat) :
    stay d pool o left q B r time=stay d pool o left q B r' time := by
  unfold stay;rw [quoted_same seen,plan_same seen]

omit [DecidableEq V] in
theorem Closed.chain {a b : Episode V} (h : Closed d o left r time a)
    (q : Closed d o a.2.2 r a.1 b) :
    Closed d o left r time (b.1,a.2.1++b.2.1,b.2.2) := by
  refine ⟨h.1.thenRun q.1,?_⟩
  dsimp only;rw [Drive.done_append,List.append_assoc]
  exact (q.2.append_left _).trans h.2

omit [DecidableEq V] in
theorem Closed.next {a : Episode V} (h : Closed d o left r time a)
    (q : Standing pool vs left o) : Standing pool vs a.2.2 o := by
  have sub : a.2.2 ⊆ left := fun _ m => h.2.subset (List.mem_append_right _ m)
  exact ⟨q.full,q.distinct,(List.nodup_append.mp (h.2.symm.nodup q.active)).2.1,
    fun p => q.separate (sub p),q.root,List.Subset.trans sub q.inside⟩

end OnlineRTSP.Refill
