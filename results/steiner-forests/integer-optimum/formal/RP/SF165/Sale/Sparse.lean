/- C21 adaptation of RP/SF167/SparsePack.lean, SHA-256 45a4ff41b2ad03447daa12781b71dd51b9fbe34e1b8046445624e28cc769b0dd. -/
import RP.SF165.Sale.Pool
import RP.SF167.Rolling
namespace R65.Sale
open R67
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq D] [QCode V] [QCode E] [QCode D] [Fintype D] [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V] {g : Net V E D} {es : List E} {P F : Finset E}
    {f : Mask D → D} {h : History E}
open R65.Sale.Pack

def objective {I : Type} [Fintype I] [DecidableEq I]
    (a : I → Bid E D) (x c : I → ℚ) (y : Mask D → ℚ) (L : Finset (Mask D)) (z : Table I) :=
  p*unit * goods c z + J*unit * interference (Bid.collision a (fun j => refundCap*y j)) z +
    J/(2*eta) * (∑ σ ∈ L, (refundCap*y σ) * risk a x σ z)

omit [Fintype E] [DecidableEq D] in
omit [QCode V] [QCode E] [QCode D] in
theorem exact_objective {I : Type} [Fintype I] [DecidableEq I]
    (a : I → Bid E D) (x c : I → ℚ)
    (g : Net V E D) (P : Finset E) (h : History E) :
    objective a x c (g.publicTime P h) (g.labels P h) =
      estimator a x c (fun j => refundCap*g.publicTime P h j) := by
  funext z
  rw [objective,estimator]
  congr 2
  apply sum_subset (subset_univ _)
  intro σ _ hn
  have he : g.publicTime P h σ=0 := le_antisymm (le_of_not_gt (fun ht =>
    hn (Net.exposure_iff.mp ht))) (g.public_nn _ _ _)
  rw [he,mul_zero,zero_mul]

def rounded (g : Net V E D) (P : Finset E) (h : History E) (M : Market E D) :=
  Jobs.rounded
    (objective M.bid M.mass (M.prices g) (g.publicTime P h) (g.labels P h)) (init M.mass)


omit [Fintype E] [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem same_round (g : Net V E D) (P : Finset E) (h : History E) (m : Market E D) :
    rounded g P h m = prices m g (g.publicTime P h) := by
  rw [rounded,Jobs.same,exact_objective]
  rfl

end
end R65.Sale
