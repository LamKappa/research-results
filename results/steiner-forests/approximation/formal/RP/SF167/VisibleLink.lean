import RP.SF167.WidePhysical
import RP.SF167.Boost
namespace R67.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {part : R → Finset E} {m : R → ℚ}
    {lead : Finset V → Mask D}

namespace Many
variable [DecidableEq V] (c : g.Many P F s Z T part m lead)
include c

theorem public_row (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F)
    {j : R} (hj : j ∈ alive T part G s) :
    (rows s G).mkQ (g.word Z j) =
      Wide.whole (shortRow s G) (coreParts F G s part) j := by
  rw [Net.word,← c.matchRow _ (mem_filter.mp hj).1,Wide.whole,map_sum,Wide.whole,
    coreParts,Finset.sum_image (c.inj h hr hg hj)]
  exact sum_congr rfl fun e he =>
    (repr_spec (shortRow s G) (c.real _ (mem_filter.mp hj).1 _ he).1).2.symm

end Many
end
end R67.Net
