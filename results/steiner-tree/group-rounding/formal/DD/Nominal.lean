import DD.Tile.Bridge
import DD.Fan.End

/-! No hypothesis regarding the endpoints, affine signs, LP solver,
or table feasibility is introduced in the nominal statement. -/
namespace DD
theorem nominal_bound : Tile.Nominal := Tile.all_rows Tile.Fan.exhaustive
end DD
