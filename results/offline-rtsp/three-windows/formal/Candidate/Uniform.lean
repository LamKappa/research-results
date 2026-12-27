import Candidate.Interface

namespace OnlineRTSP
variable {n k : Nat}

theorem window_run {vm : Machine} {p : Policy k} {q : Poly} (code : Implements vm p q)
    (d : Data n) (s : Seed k) {r : Calendar n} (valid : Valid r)
    (sound : SoundOn d (p d)) {j : Nat} {t : Rat} (clk : Clock r j t)
    {fuel : Nat} (maxStep : j + fuel = 2 * inputBits d r + 1) :
    ∃ ticks, Execution vm d s r t (later t (p d s r)) ticks ∧
      ticks ≤ fuel*(phasePoly k q).atN (inputBits d r) := by
  induction fuel generalizing t j with
  | zero => have h := (clk.resources d).1;omega
  | succ f ih =>
    obtain ⟨used,out,bd⟩ := code d s r valid j t clk
    have bill := block_charge clk out bd
    have clock : Timely t (preview (p d s) t (Released r t)) := preview_timely (p:=p) sound s r valid clk.time
    by_cases complete : pending r t = []
    · have eq : preview (p d s) t (Released r t) = later t (p d s r) := by
        unfold preview;rw [dummy_done complete]
      rw [eq] at out bill clock
      refine ⟨_, .close ((view_closed ..).mpr complete) clock out,?_⟩
      rw [Nat.succ_mul]
      omega
    · have notAll : ¬ClosedView (Released r t) = true := fun h => complete ((view_closed ..).mp h)
      obtain ⟨rest,run,limit⟩ := ih (Clock.step clk complete) (by omega)
      have m := Execution.part notAll clock out run
      rw [window_exact valid clk.time (sound.1 s)] at m
      refine ⟨_,m,?_⟩
      rw [Nat.succ_mul,Nat.add_comm (f*_)]
      exact Nat.add_le_add bill limit

/-- Charges the seed once per execution. It is then copied as part of the
    complete input buffer at every window, never independently resampled. -/
def RunsIn (vm : Machine) (q : Poly) (d : Data n) (s : Seed k)
    (r : Calendar n) (w : Log n) : Prop :=
  ∃ ticks, Execution vm d s r 0 w ticks ∧ k + ticks ≤ q.atN (inputBits d r)

theorem implements_run {vm : Machine} {p : Policy k} {q : Poly} (code : Implements vm p q)
    (d : Data n) (s : Seed k) {r : Calendar n} (valid : Valid r)
    (ok : SoundOn d (p d)) :
    RunsIn vm (runningPoly k q) d s r (p d s r) := by
  obtain ⟨ticks,out,limit⟩ := window_run code d s valid ok (.init r)
      (fuel:=2*inputBits d r+1) (Nat.zero_add _)
  rw [later_start (ok.2 s _ valid)] at out
  exact ⟨_,out,Nat.add_le_add_left limit _⟩

def CorrectRuns (vm : Machine) (q : Poly) (p : Policy k) : Prop :=
  ∀ {n : Nat} (d : Data n), SoundOn d (p d) ∧
    ∀ s r, Valid r → RunsIn vm q d s r (p d s r)

/-- The algorithm and the polynomial are chosen before every item of input.
    No bound can be provided by a different, faster machine. -/
def DeterministicTheorem : Prop :=
  ∃ (vm : Machine) (q : Poly) (p : Policy 0),
    CorrectRuns vm q p ∧ ∀ {n : Nat} (d : Data n), BoundEach d (p d) (219/100)

def RandomizedTheorem : Prop :=
  ∃ (vm : Machine) (q : Poly) (p : Policy 256),
    CorrectRuns vm q p ∧ ∀ {n : Nat} (d : Data n), BoundMean d (p d) (213/100)

theorem combine_D {vm : Machine} {q : Poly} {p : Policy 0}
    (price : CoreD p) (program : Implements vm (normalized p) q) :
    DeterministicTheorem := by
  have h : PointwiseTarget (normalized p) := reduce_D p price
  refine ⟨vm, runningPoly 0 q, normalized p, ?_,fun {_} d => (h d).2⟩
  intro n d
  exact ⟨(h d).1,fun s r v => implements_run program d s v (h d).1⟩

theorem combine_R {vm : Machine} {q : Poly} {p : Policy 256}
    (price : CoreR p) (program : Implements vm (normalized p) q) :
    RandomizedTheorem := by
  have h : ExpectedTarget (normalized p) := reduce_R p price
  refine ⟨vm,runningPoly 256 q, normalized p,?_,fun {_} d => (h d).2⟩
  intro n d
  exact ⟨(h d).1,fun s r v => implements_run program d s v (h d).1⟩

end OnlineRTSP
