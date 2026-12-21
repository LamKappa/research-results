import Word3.ProbePrefix

/-! The very same tail rows chosen by Rank.Data.finish act on the real
packet sets. This links the cheap second test, including rejected trials,
to a count-only execution on the trial's actual tail coordinates. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {α G T H A J I : Type} {m k d v : ℕ}
  [Fintype G] [DecidableEq G]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  [Fintype I] [DecidableEq I]
  (b : Block G T H (A × J) A k) (R : Rows I (ell p d) k)
  (X : Rank.Data α p m) 
  [DecidableEq α] {h l : ℕ} (E : Split p h l d (Hi I H A) (Band I T J)) (K : ℕ)

def startEvents :=
  report b R X (middle E X K) (0 : Rank.Dig p m →ₗ[ZMod p] Rank.Dig p 0)

def history (v : ℕ) := X.finish K h l (startEvents b R X E K) v

def checks (v : ℕ) :=
  let Z := history b R X E K v
  X.tailChecks Z.1 Z.2 K

def chosenRow (v : ℕ) := Rank.chooseRow p m (2*K) (checks b R X E K v)

def tailMap : (v : ℕ) → (Rank.Dig p m →ₗ[ZMod p] Rank.Dig p v)
  | 0 => 0
  | v+1 => Rank.Plan.prepend (tailMap v) (chosenRow b R X E K v)

theorem trace_next (v : ℕ) :
    history b R X E K (v+1) =
      let Z := history b R X E K v
      (Z.1.lowStep (chosenRow b R X E K v),Z.2.trial (chosenRow b R X E K v)) := rfl

theorem same_report (v : ℕ) :
    (history b R X E K v).2 =
      report b R X (middle E X K) (tailMap b R X E K v) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [trace_next,tailMap,report_step]
    exact congrArg (fun s : Rank.Returns (Layered b R α) p m (ell p d) =>
      s.trial (chosenRow b R X E K v)) ih

theorem same_high (v : ℕ) :
    (history b R X E K v).1.high = (X.middle K h l).high := by
  induction v with
  | zero => rfl
  | succ _ ih => exact ih

theorem same_pass (v : ℕ) (x y : Rank.Dig p m) :
    (history b R X E K v).1.full x = (history b R X E K v).1.full y ↔
      middle E X K x = middle E X K y ∧
      tailMap b R X E K v x = tailMap b R X E K v y := by
  induction v with
  | zero =>
    change (X.middle K h l).full x = (X.middle K h l).full y ↔ _
    rw [middle,packed_eq,tailMap]
    simp
  | succ v ih =>
    rw [trace_next]
    dsimp only
    rw [Rank.Plan.lowStep_refines _ _ x y,ih,tailMap,Rank.Plan.prepend_eq,and_assoc]

def trialMap (v : ℕ) (i : Rank.Index p m (2*K)) :=
  Rank.Plan.prepend (tailMap b R X E K v) (Rank.menu p m (2*K) i)

theorem same_trial (v : ℕ) (i : Rank.Index p m (2*K)) :
    (history b R X E K v).2.trial (Rank.menu p m (2*K) i) =
    report b R X (middle E X K) (trialMap b R X E K v i) := by
  rw [same_report,trialMap,report_step]

variable (v : ℕ) (rh : Codec (Direct p d × Phys.Inter I G))
    (lh : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) (Rank.Dig p v)))
    (l' : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) (Rank.Dig p (v+1))))

theorem screen_before :
    (checks b R X E K v).second.before =
      scoreByLengths b R X (middle E X K) (tailMap b R X E K v) rh lh := by
  change (history b R X E K v).2.total = _
  rw [same_report,report_total b R X _ _ rh lh]

theorem screen_value (i : Rank.Index p m (2*K)) :
    (checks b R X E K v).second.value i =
      scoreByLengths b R X (middle E X K) (trialMap b R X E K v i) rh l' := by
  change ((history b R X E K v).2.trial (Rank.menu p m (2*K) i)).total = _
  rw [same_trial,report_total b R X _ _ rh l']

theorem test_by_lengths (i : Rank.Index p m (2*K)) :
    (checks b R X E K v).second.Pass i ↔
    scoreByLengths b R X (middle E X K) (trialMap b R X E K v i) rh l' * p ≤
      8 * scoreByLengths b R X (middle E X K) (tailMap b R X E K v) rh lh := by
  rw [Rank.Test.Pass,screen_value b R X E K v rh l',screen_before b R X E K v rh lh]
  rfl

end Word3.Probe
