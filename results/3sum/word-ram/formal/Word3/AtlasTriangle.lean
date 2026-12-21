/- Adapted from OpenAI, openai/math, commit
d8a83e95f2784780115951f4e26343f0de305676, Apache License 2.0,
lean/OAI/LinearAlgebra/SpectralBooks/TriangleSemiperimeter.lean.
Change: allow repeated marks via the translated Atlas point. -/
import Word3.Intrinsic
import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter

/-! Transfer of the three-site inequality from SpectralBooks. The
placement may identify sites. No change in spectrum point is made between
the three wire comparisons. -/
noncomputable section
namespace Word3.Diagonal
open OAI.LinearAlgebra
open MatrixExponent SpectralBooks SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {F X : Type} [Field F] [MetricSpace X]

theorem semiperimeter (A : Prices.Atlas F X) (x y z : X) :
    2 * cost A {x,y,z} ≤ dist x y + dist y z + dist z x := by
  let v : Fin 3 → X := ![x,y,z]
  obtain ⟨φ,d,hd,h⟩ := point A v
  have edge (i j : Fin 3) :
      d * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal F {i,j} (Fin 2))) : ℝ) =
        dist (v i) (v j) := by
    rw [← h {i,j} (by simp),Finset.image_insert,Finset.image_singleton, pair]
  have full : cost A {x,y,z} = d := by
    have ht := h Finset.univ Finset.univ_nonempty
    rw [ofRaw_maskDiagonal_univ, ofRaw_diagonal_fin_eq_natCast] at ht
    have hm := map_natCast (normalizedSpectrum.toRingHom φ) 2
    change φ.val (2 : TensorClass.{0} (Fin 3) F) = 2 at hm
    simpa [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide,v,hm] using ht
  have q := mul_le_mul_of_nonneg_left (two_le_sum_wire_logs F φ) hd
  dsimp only at q
  rw [mul_add, mul_add, edge, edge, edge] at q
  rw [full,mul_comm]
  exact q

end Word3.Diagonal
