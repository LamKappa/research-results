import Candidate.CoreDispatch
import Candidate.RunDecision
namespace OnlineRTSP.Bit
open Stack Network Geo Controller Deterministic
variable {I A : Type} {N n : I → Nat} {s : I → Expr} {m : ∀ i, MapData (n i)}
    {d : ∀ i, Data (n i)} {r : ∀ i, Calendar (n i)} {k u : I → Rat} {J : Nat}

variable {g : Enclose.Book}

theorem second_made (f : Enclose.ClosedBook g) (numeric : entireD=true) (J : Nat) :
    AfterCode J (remainingController J g) := by
  intro I N n s m r seed h dates _ _ valid sm no
  exact (h.asDock valid sm dates no).funded numeric f

theorem audited_D (f : Enclose.ClosedBook g) (numeric : entireD=true) (big : 77*epochs≤J) :
    CoreProgram (Controller.program J (unitD J g)) :=
  d_program f (FirstController (second_made f numeric J)) big

theorem one_D_machine (f : Enclose.ClosedBook g) (numeric : entireD=true) (big : 77*epochs≤J) :
    ∃ vm q, CorrectRuns vm q (completeD J g) ∧
      ∀ {n : Nat} (d : Data n), BoundEach d (completeD J g d) (219/100) := by
  obtain ⟨vm,p,exec⟩ := CoreProgram.emits (audited_D f numeric big)
  have claim : PointwiseTarget (completeD J g) := Controller.pointwise f numeric big
  refine ⟨vm,runningPoly 0 p,?_,fun {_} d => (claim d).2⟩
  intro n d
  exact ⟨(claim d).1,fun s r v => implements_run exec d s v (claim d).1⟩

theorem proof_D (f : Enclose.ClosedBook g) (numeric : entireD=true) :
    DeterministicTheorem := by
  obtain ⟨vm,p,k,c⟩ := one_D_machine (J:=layers) f numeric (by decide +kernel)
  exact ⟨vm,p,completeD layers g,k,c⟩

end OnlineRTSP.Bit

