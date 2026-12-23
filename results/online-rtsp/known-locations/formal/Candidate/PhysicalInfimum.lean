import Candidate.Causality

/-! A time point is queried only for rational lower bounds. This relaxation
    also covers waiting times with no rational representation: an observer
    may take the cut of all rationals at or below the time. -/
namespace OnlineRTSP
variable {n : Nat}

abbrev TimeCut := Rat → Prop

def stamp (t : Rat) : TimeCut := fun l => l ≤ t
def takes (s : TimeCut) (dt : Rat) (u : TimeCut) : Prop := ∀ l, s l → u (l+dt)

theorem takes_stamp (a b c : Rat) :
    takes (stamp a) b (stamp c) ↔ a+b ≤ c := by
  unfold takes stamp
  constructor
  · intro h;exact h a (by grind)
  · intro h l h';grind

/-- The comparison order records only service starts. Idle gaps, detours
    and transit through locations before release are permitted. The cuts
    need not be computable, Dedekind-complete, or given to the vehicle. -/
inductive Chronology (d : Data n) (r : Calendar n) :
    Site n → TimeCut → List (Fin n) → TimeCut → Prop where
  | home {x a c} : takes a (d.dist x none) c → Chronology d r x a [] c
  | step {x a i xs c u v} : takes a (d.dist x (some i)) u → u (r i) →
      takes u (d.work i) v → Chronology d r (some i) v xs c →
      Chronology d r x a (i::xs) c

theorem Chronology.lower {d : Data n} {r : Calendar n} {x : Site n} {a c : TimeCut}
    {xs : List (Fin n)} (h : Chronology d r x a xs c) (l : Rat) (le : a l) :
    c (finish d r x l xs) := by
  induction h generalizing l with
  | home m => exact m l le
  | @step x a i xs c u v m notice serve _ ih =>
    rw [finish]
    apply ih
    apply serve
    rw [Rat.max_def]
    split
    · exact notice
    · exact m _ le

theorem finish_chronology (d : Data n) (r : Calendar n) (x : Site n) (a : Rat)
    (xs : List (Fin n)) : Chronology d r x (stamp a) xs (stamp (finish d r x a xs)) := by
  induction xs generalizing x a with
  | nil => exact .home ((takes_stamp ..).mpr (by rw [finish];grind))
  | cons i is ih =>
    rw [finish]
    let u := max (a+d.dist x (some i)) (r i)
    apply Chronology.step (u:= stamp u) (v:= stamp (u+d.work i))
    · rw [takes_stamp]; unfold u; grind
    · unfold stamp u; grind
    · rw [takes_stamp];grind
    · exact ih _ _

def HasCompletion (d : Data n) (r : Calendar n) (c : TimeCut) : Prop :=
  ∃ xs, Full xs ∧ Chronology d r none (stamp 0) xs c

/-- Attained on a rational, explicit, nonpreemptive path and a lower bound
    even for the larger class of arbitrary comparison chronologies. -/
theorem offline_lower_all (d : Data n) (r : Calendar n) :
    HasCompletion d r (stamp (OPT d r)) ∧
    (∃ xs, Feasible d r xs ∧ elapsed d xs = OPT d r) ∧
    ∀ c : TimeCut, (∀ a b, a ≤ b → c b → c a) → HasCompletion d r c → c (OPT d r) := by
  refine ⟨⟨optimumOrder d r,optimum_full d r,finish_chronology ..⟩,OPT_attained d r,?_⟩
  rintro c mono ⟨xs,full,run⟩
  exact mono _ _ (OPT_le_order d r full) (run.lower 0 (by unfold stamp;grind))

theorem takes_join {a b c : TimeCut} {d e : Rat} (u : takes a d b) (v : takes b e c) :
    takes a (d+e) c := by
  intro t h
  rw [← Rat.add_assoc]
  exact v _ (u _ h)

theorem takes_shortcut {a b c : TimeCut} (d : Data n) (x y z : Site n)
    (mono : ∀ i j, i ≤ j → c j → c i)
    (u : takes a (d.dist x y) b) (v : takes b (d.dist y z) c) :
    takes a (d.dist x z) c := by
  intro t h
  have := d.tri x y z
  exact mono _ _ (by grind) (takes_join u v _ h)

end OnlineRTSP
