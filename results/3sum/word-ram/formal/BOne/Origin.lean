import BOne.ComputeSizes
import BOne.Task

/-! Layout parameters for the first-index, count and signed-weight
dictionaries. Here k is the repetition stride, never the minor order.
The latter is always Size.order. -/
set_option autoImplicit false
noncomputable section
namespace BOne.Setup
open Word3
variable {κ p m k w : ℕ} [Fact p.Prime]

structure Rig (κ p m k : ℕ) [Fact p.Prime] where
  settings : Size.Parameters κ p m Size.flagSize Size.truncation
  stride : 0 < k

structure Data (T : Rig κ p m k) (w : ℕ) where
  n : ℕ
  inst : Instance
  large : Size.Parameters.cutoff κ p m k ≤ n
  ok : Admissible inst n κ w
  base : ℕ
  small : base ≤ n+2

namespace Data
variable {T : Rig κ p m k} (x : Data T w)

def physical : Physical.Source T.settings k w :=
  ⟨x.n,x.inst,T.stride,x.large,x.ok⟩

def cells (_x : Data T w) := 0
def bits (_x : Data T w) := 0
def copies := x.physical.s
def dim := x.physical.d
def z := x.physical.z

abbrev turn (c : Carry.Pattern x.dim) :
    Physical.Task p m Size.order (Size.fixedBase κ) κ w Size.invSlack :=
  ⟨x.n,x.inst,x.copies,x.dim,c,x.physical.input⟩

theorem bound : 2 ≤ x.n := x.physical.input.size.npos

end Data
end BOne.Setup
