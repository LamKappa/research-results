import DD.Nominal
import DD.Block.Proof

/-! Full continuous comparison for arbitrary finite-clock branches.
No shape, pricing, quadrature or solver certificate is an external
argument of this declaration. -/
namespace DD
theorem treeComparison : Twig.Comparison :=
  Block.compare nominal_bound
end DD
