import Candidate.Offline2087.Pick
import Candidate.Offline2087.Rounding

/-! §8.1 and §§8.5–8.6. A route is used to prove the existence of the
right branch. No such route, costs or colors are arguments to the machine. -/
namespace Offline2087
open OnlineRTSP OnlineRTSP.Bit Lattice
variable {n : Nat}

def timeGrid (I : Input n) := upper I/bucket
def stepSize (I : Input n) := timeGrid I/((coreN I:Rat)+1)

theorem lattice_facts {I : Input n} (h : 0 < upper I) :
    0 < timeGrid I ∧ 0 < stepSize I ∧
    ((coreN I:Rat)+1)*stepSize I = timeGrid I ∧ 1000000*timeGrid I = upper I := by
  have a : 0 < timeGrid I := by unfold timeGrid bucket;grind
  have b : 0 < (coreN I:Rat)+1 := by have := Rat.natCast_nonneg (a:=coreN I);grind
  have e : stepSize I*((coreN I:Rat)+1) = timeGrid I :=
    Rat.div_mul_cancel (Rat.ne_of_gt b)
  exact ⟨a,(Rat.mul_lt_mul_right b).mp (by rw [e,Rat.zero_mul];exact a),
    by rw [Rat.mul_comm,e],by unfold timeGrid bucket;grind⟩

abbrev Orders (I : Input n) := List (Fin (coreN I))
def traceSteps (I : Input n) (xs : Orders I) := journey (core I) none 0 xs
def wholeCost (I : Input n) (xs : Orders I) :=
  sumOn (traceSteps I xs) (price (core I).d (stepSize I))
def lateCost (I : Input n) (xs : Orders I) (T : Rat) :=
  sumOn (traceSteps I xs) (due (core I).d (stepSize I) (timeGrid I) T)
def relevant (I : Input n) (xs : Orders I) (T : Rat) :=
  ∃ v ∈ traceSteps I xs, T ≤ Lattice.stamp (timeGrid I) v.departure

structure Comparison (I : Input n) (xs : Orders I) : Prop where
  full : Full xs
  allowed : finish (core I).d (core I).r none 0 xs ≤ upper I
  small : wholeCost I xs ≤ 2*upper I

/-- One output for all suffixes. Here p_i is f_* minus its tail price.
This interface carries the *actual returned sequence* of the same row. -/
structure Realization (I : Input n) (xs : Orders I) (p : Plan (coreN I)) : Prop where
  covers : Full (service p)
  path : Joined (core I) none p
  total : paid p ≤ targetGamma * wholeCost I xs
  suffix : ∀ a v z, p = a ++ v::z →
    relevant I xs v.atTime ∧
    paid (v::z) ≤ targetGamma * wholeCost I xs - (wholeCost I xs - lateCost I xs v.atTime)

theorem benchmark (I : Input n) (h : 0 < upper I) :
    ∃ xs : Orders I, Comparison I xs ∧
      wholeCost I xs ≤ optimum I + upper I/bucket ∧
      ∀ T, relevant I xs T → T + lateCost I xs T ≤ optimum I + (1+1)*upper I/bucket := by
  let xs := optimumOrder (core I).d (core I).r
  have full : Full xs := optimum_full _ _
  have len : xs.length = coreN I := full.length_eq.trans List.length_finRange
  have lower : finish (core I).d (core I).r none 0 xs ≤ optimum I := by
    change optimum (core I) ≤ optimum I
    rw [core_opt I];grind
  have cap : optimum I ≤ upper I := (fallback_spec I).2.2.1
  obtain ⟨u,v,w,_⟩ := lattice_facts h
  have a := total_le (core I) v none 0 xs
  rw [len,w] at a
  change 0+wholeCost I xs ≤ _ at a
  have g : timeGrid I ≤ upper I := by unfold timeGrid bucket;grind
  refine ⟨xs,⟨full,Rat.le_trans lower cap,by grind⟩,?_,?_⟩
  · change _ ≤ _ + timeGrid I;grind
  · intro T ev
    have d := suffix_le (core I) v u none 0 T xs ev
    rw [len,w] at d
    change T + lateCost I xs T ≤ _ at d
    unfold timeGrid at d
    unfold bucket at d ⊢
    grind

theorem recover_comparison (I : Input n) (h : 0 < upper I) {xs : Orders I}
    (cmp : Comparison I xs) {v : Hop (coreN I)} (m : v ∈ traceSteps I xs) :
    v.departure ≤ Lattice.stamp (timeGrid I) v.departure ∧
    Lattice.stamp (timeGrid I) v.departure ≤ upper I ∧
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 1000000 ∧ Lattice.stamp (timeGrid I) v.departure = (k:Rat)*timeGrid I := by
  obtain ⟨a,_,_,d⟩ := lattice_facts h
  have b := journey_range (core I) none 0 xs v m
  have z := stamp_top a v.departure (by rw [d];exact Rat.le_trans b.2 cmp.allowed)
  rw [d] at z
  exact ⟨z.1,z.2,stamp_cell a b.1⟩

/-- Conditional interface, still to be discharged by the colored graph table. -/
def represents (menu : Menu) : Prop :=
  ∀ i : Case, 0 < upper i.inp → ∀ xs, Comparison i.inp xs →
    ∃ p, Realization i.inp xs p ∧ restore i.inp (service p) ∈ menu i

theorem root_to_machine {menu : Menu} (alg : Calc Case.total source menu)
    (table : represents menu) : Certifies (selectPlan menu) := by
  apply close_menu alg
  intro i
  let I := i.inp
  by_cases up : 0 < upper I
  · obtain ⟨xs,cmp,tot,tails⟩ := benchmark I up
    obtain ⟨p,row,mem⟩ := table i up xs cmp
    refine ⟨_,.tail _ mem,finish_from_table I p row.covers row.path (wholeCost I xs)
      tot row.total ?_⟩
    intro a v z eq
    obtain ⟨active,ok⟩ := row.suffix a v z eq
    have t := tails _ active
    exact ⟨wholeCost I xs - lateCost I xs v.atTime,by grind,ok⟩
  · have cap : optimum I ≤ upper I := (fallback_spec I).2.2.1
    have nn : 0 ≤ optimum I := OPT_nonnegative _ _
    exact ⟨backup i,.head _,zero_output I (by grind) _ (fallback_spec I).1⟩

end Offline2087
