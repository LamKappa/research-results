import DD.Tile.Settled
import DD.Tile.Invoice
import DD.Tile.Height
import DD.Tile.Top
import DD.Tile.Range

/-! Real nominal inequalities, separated from the finite proof payload.
Only the full proof over Job.pool may instantiate all_rows. -/
namespace DD.Tile
open Signal
def Nominal : Prop :=
  (∀ (a : Job) (b : Geo) (direct : Bool), Layout a → Solo a b direct →
    Price.margin * a.shapeError b ≤ a.unaryValue b direct) ∧
  (∀ (a : Job) (b : Geo), Layout a → Twin a b → Price.margin * b.y ≤ a.dualValue b)

theorem all_rows (data : Fan.Done Job.pool) : Nominal :=
  ⟨fun _ _ _ l u => unary_bound (data _ l.member) u,
   fun _ _ l v => twin_bound (data _ l.member) v⟩
end DD.Tile
