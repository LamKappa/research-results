import Candidate.CloseSequence
import Candidate.FirstRun
import Candidate.RealSteps
import Candidate.Terminals
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {raw path k : List V} {J : Nat} {rate : Rat}

variable {rule : Ball V → List V × List V} {B : Rat}

variable {j : Drive.Journal V} {c : Cell}


theorem remains_total (h : Geometry d pool o se s t K)
    (sub : H ⊆ backbone d pool se t o) (nd : H.Nodup) (left : V → List V) :
    sumOn H (fun v => via d v v (collectLeft d se t left v)) ≤ oldSum d se t o left := by
  apply collect_by_group h.assembly nd sub
  · intro x _ p
    simp only [collectLeft,p,Option.isSome_none,Bool.false_eq_true,ite_false,via_nil,d.diag]
  · intro a m _
    have e := (cell_iff.mp (contact_iff.mp (h.assembly.center m)).1).2
    rw [collectLeft,e];exact Rat.le_refl
  · exact fun _ _ => Route.via_pos ..

theorem closing_price (h : Geometry d pool o se s t K)
    (sub : o::line ⊆ backbone d pool se t o) (nd : (o::line).Nodup) (done : List V)
    (left : V → List V) :
    via d o o (restOrder d se t done left (o::line)) ≤ via d o o line+oldSum d se t o left := by
  have k := final_price d se t done left o o (o::line)
  rw [via_step,d.diag,Rat.zero_add] at k
  exact Rat.le_trans k (Rat.add_le_add_left.mpr (remains_total h sub nd left))

def closeTrip (d : Space V) (se : List (Ball V)) (t : Stage V) (o : V) (done : List V)
    (left : V → List V) (line : List V) (r : V → Rat) (time : Rat) :=
  Drive.finishAt d r o o time (restOrder d se t done left (o::line))

omit [DecidableEq V] in
def ClosedBudget (d : Space V) (r : V → Rat) (pool : List V) (o : V)
    (done : List V) (time cap : Rat) (ride : Rat × Drive.Script V) : Prop :=
  Drive.Runs d r o time ride.2 o ride.1 ∧
    (done++Drive.done ride.2).Perm pool ∧ ride.1 ≤ cap

theorem final_ride (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (c : Outstanding d pool se t o done left) (good : done.Nodup)
    (sub : o::line ⊆ backbone d pool se t o) (nd : (o::line).Nodup)
    (cover : activePoints d pool se t o done ⊆ o::line) (time : Rat)
    (last : ∀ x, r x ≤ finish) :
    ClosedBudget d r pool o done time (max time finish+via d o o line+oldSum d se t o left)
      (closeTrip d se t o done left line r time) := by
  unfold closeTrip
  refine ⟨Drive.end_runs ..,?_,?_⟩
  · rw [Drive.visited_end];exact complete_jobs c h all good nd sub cover
  · have cost := closing_price h sub nd done left
    rw [Rat.add_assoc]
    exact Rat.le_trans (Drive.end_limit d _ _ _ (fun x _ => last x))
      (Rat.add_le_add_left.mpr cost)

omit [DecidableEq V] in
theorem Dated.released (k : Dated d r pool o C p) (all : ∀ v, v ∈ pool) (x : V) : r x ≤ C := by
  by_cases e : C<r x
  · obtain ⟨z,m,_,q⟩ := k.pin all k.nonneg e
    obtain ⟨a,b,eq⟩ := List.mem_iff_append.mp m
    have h := clock_suffix k eq
    have u : 0 ≤ Network.length d z.1 (roadList o b) := nn_sum (fun _ _ => d.pos ..)
    grind
  · grind

theorem OpeningFacts.close (a : OpeningFacts d pool se s t o c line J r C p H j)
    (h : Geometry d pool o se s t (2*sparseFactor J))
    (all : ∀ v, v ∈ pool) (clock : Dated d r pool o C p)
    (price : 34/100 ≤ basis c.target)
    (ready : ∀ x, r x ≤ j.1) :
    let left := ringOrder d pool se s t o H (proportion c.target) r j
    ClosedBudget d r pool o (Drive.done j.2.1) j.1 (219/100*C)
      (closeTrip d se t o (Drive.done j.2.1) left line r j.1) := by
  have p := a.returned.near.1
  have k := final_ride h all a.returned.stock a.actual.distinct p.subset
    (p.symm.nodup (h.nd.filter _))
    (fun _ m => p.symm.subset (active_subset d pool se t o _ m)) j.1 ready
  refine ⟨k.1,k.2.1,Rat.le_trans k.2.2 ?_⟩
  have k0 : 1+via d o o line ≤ staticAllowance*C := by
    rw [show staticAllowance=1+6*tau by decide +kernel]
    exact h.base all clock a.returned.near a.returned.unit
  apply already_released k0 (Route.via_pos ..)
  have := a.returned.paid;grind

end OnlineRTSP.Geo
