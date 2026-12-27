import Candidate.Offline2087.Physical
import Candidate.Expand

/-! §1.1. Collapse midpoint labels at zero distance only after charging
each nonpreemptive job. The depot class is discharged at the end. -/
namespace Offline2087
open OnlineRTSP
variable {n : Nat}

def coreN (I : Input n) := size (shadow I.d)
def core (I : Input n) : Input (coreN I) :=
  ⟨reduced (shadow I.d), grouped (shadow I.d) (shifted I.d I.r),
    grouped_nonnegative _ (shifted_nonneg I.d I.release_nn)⟩

def depot (I : Input n) := depotDate (shadow I.d) (shifted I.d I.r)
def restore (I : Input n) (xs : List (Fin (coreN I))) : List (Fin n) :=
  unpackJobs (shadow I.d) xs ++ cluster (shadow I.d) none

theorem core_le (I : Input n) : coreN I ≤ n := size_le _
theorem core_strict (I : Input n) : Strict (core I).d := reduced_strict _
theorem core_zero (I : Input n) : ZeroWork (core I).d := fun _ => rfl
theorem core_opt (I : Input n) :
    optimum I = max (optimum (core I)) (depot I) := by
  change OPT I.d I.r = _
  rw [← OPT_shadow,OPT_reduced_eq (shadow_work I.d)]
  rfl

theorem restore_full (I : Input n) {xs : List (Fin (coreN I))} (h : Full xs) :
    Full (restore I xs) := unpack_full (shadow I.d) h

theorem restore_cost (I : Input n) {xs : List (Fin (coreN I))} (h : Full xs) :
    finish I.d I.r none 0 (restore I xs) ≤
      max (finish (core I).d (core I).r none 0 xs) (depot I) := by
  let D := shadow I.d
  let R := shifted I.d I.r
  let w := asLog (core I).d (start (coreN I)) (direct (core I).d (core I).r none 0 xs)
  obtain ⟨run,js,endp⟩ := direct_log (core I).d (core I).r none 0 xs
  have good : OnlineRTSP.Good (reduced D) (grouped D R) w :=
    ⟨run,congrArg Pose.site endp,
     by change Full (jobs (realize w)); unfold w start; rw [js];exact h⟩
  have cost : makespan (reduced D) w = finish (core I).d (core I).r none 0 xs :=
    congrArg Pose.now endp
  obtain ⟨ok,eq⟩ := restored_spec (shadow_work I.d) good
  have cheaper := direct_le ok
  have jobs_eq : jobs (realize (restored D R w)) = restore I xs := by
    unfold restored
    rw [realize_append,jobs_append]
    have e : jobs (realize w) = xs := js
    have c := (homeBlock_spec (d:=D) (shadow_work I.d) R (makespan (reduced D) w)).2.1
    have d := (explode_jobs D w).trans (congrArg (unpackJobs D) e)
    exact congr (congrArg List.append d) c
  change finish D R none 0 (jobs (realize (restored D R w))) ≤
    makespan D (restored D R w) at cheaper
  rw [jobs_eq,eq,cost] at cheaper
  unfold D R at cheaper
  rw [full_shadow_cost _ _ (restore_full I h)] at cheaper
  exact cheaper

theorem transfer (I : Input n) {xs : List (Fin (coreN I))} (h : Full xs)
    (price : 8000000000 * finish (core I).d (core I).r none 0 xs ≤
              16695661739 * optimum (core I)) :
    Good I (readOrder I (restore I xs)) := by
  refine ⟨readOrder_valid I (restore_full I h), ?_⟩
  have a := core_opt I
  have b := restore_cost I h
  have l : 0 ≤ optimum I := OPT_nonnegative I.d I.r
  change 8000000000 * finish I.d I.r none 0 (restore I xs) ≤ _
  grind

theorem depotOnly (I : Input n) (h : coreN I = 0) :
    Good I (readOrder I (restore I (List.finRange (coreN I)))) := by
  apply transfer I (List.Perm.refl _)
  have e : List.finRange (coreN I) = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_finRange,h])
  rw [e,finish,(core I).d.diag]
  have : 0 ≤ optimum (core I) := OPT_nonnegative _ _
  grind

end Offline2087
