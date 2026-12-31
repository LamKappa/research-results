import RP.SF165.Stop.Bake

namespace R65.Stop.Units
noncomputable section
open Finset
open scoped Classical

variable {V W : Type} [DecidableEq V] [QCode V]
def fill (A : Auction V W) (r : Register V W) := r.2.1 ++ A.spare r.2.1

theorem from_register (A : Auction V W) :
    fill A (A.run A.limit) = A.bake := by
  rw [Auction.bake]
  rfl

end
end R65.Stop.Units
