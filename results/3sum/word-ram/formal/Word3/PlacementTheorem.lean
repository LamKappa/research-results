import Word3.ArrayPower
import Word3.AtlasTriangle
import Word3.Submodular

/-! Unconditional bound for the six-budget placement. This result does
not charge evaluation of the resulting formula. -/
noncomputable section
namespace Word3
open OAI.LinearAlgebra.MatrixExponent.Spectral

theorem prices (F : Type) [Field F] : Geom.AdmitsPrices F :=
  Geom.admits_of_diagonal Diagonal.semiperimeter
    (fun A _ _ h => Diagonal.submodular A h)

theorem fixed_table {F Y : Type} [Field F] [Fintype Y] {m e : ℕ} {t : (Fin 3 → Y) → F}
    (fit : Tensor.pad Unit (Tensor.array t) ≤ Format.resources F m e) :
    ∃ k : ℕ, 0 < k ∧ Decomposition.Formula t k (2^((Format.width m e+2)*k)) :=
  Decomposition.existence (prices F) fit

end Word3
