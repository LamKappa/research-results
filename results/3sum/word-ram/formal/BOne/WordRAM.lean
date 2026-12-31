import BOne.Concrete
import BOne.Closed

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 16384
namespace BOne.Verified
open Word3

/-! Deterministic integer 3SUM on a short-word RAM. Each existential
program precedes the quantified size and input. The writable span,
all output rows and both resource inequalities refer to one run.

The models are Word3.Ram.Run, Word3.Admissible, Word3.Instance.Rows
and BOne.Single.rows. The compact single-list statement also exposes
the symmetry identities at the output. -/

theorem allTargets : OnThree := on_three three

theorem distinctPartners : OnSingle := on_single native

theorem main : OnThree ∧ OnSingle := ⟨allTargets,distinctPartners⟩

/- Quantitative slack for the three-table subroutine, before the
extra calls needed for distinct single-list witnesses. -/
set_option exponentiation.threshold 2100000 in
theorem threeWithSlack (κ w : ℕ) (hk : 0 < κ) :
    ∃ (c : Ram.Code) (d C : ℕ) (A B : ℝ), 0 < d ∧ 0 < C ∧ 0 < A ∧ 0 < B ∧
      ∀ n (x : Instance), Admissible x n κ w →
        ∃ y s t, Completion c n d x y s t ∧ x.Rows y ∧
          limit n d ≤ 2^(((n+2).log2+1)*d) ∧
          total n s t^10000 ≤ C*(n+2)^18158 ∧ s^100000 ≤ C*(n+2)^162883 ∧
          total n s t^1000000 ≤ C*(n+2)^1815797 ∧ s^1000000 ≤ C*(n+2)^1628824 ∧
          (0 < n → (total n s t : ℝ) ≤ A*(n:ℝ)^((18158:ℝ)/10000) ∧
                    (s:ℝ) ≤ B*(n:ℝ)^((162883:ℝ)/100000)) :=
  RankInput.explicit rank κ w hk

end BOne.Verified
