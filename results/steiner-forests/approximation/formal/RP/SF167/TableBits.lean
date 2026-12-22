import RP.SF167.BitSize

/-! End-to-end coefficient bound for the very LP paired with the sparse solver. -/
namespace R67
open Finset

namespace Matrix
variable {X : Type}
def Form.fits (b : ℕ) (f : Form X) :=
  Fits b f.base ∧ ∀ t ∈ f.terms, Fits b t.2

variable {E D : Type}

def Problem.fits (b : ℕ) (p : Problem E D) :=
  p.minimize.fits b ∧ ∀ l ∈ p.rows, l.left.fits b ∧ l.right.fits b

end Matrix
end R67
