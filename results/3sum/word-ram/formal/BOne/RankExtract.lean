import OAI.LinearAlgebra.SpectralBooks.Tensor
import Word3.IntegerTable

/-!
The exact downstream interface to the rank question. A strict estimate
on the ordinary Kronecker asymptotic rank over the rationals suffices,
with no assumption about a sequence of executable decompositions.
The estimates for the specific table are a separate obligation.
-/
noncomputable section
set_option autoImplicit false
namespace BOne.Rank
open Word3 OAI.LinearAlgebra.SpectralBooks
open OAI.MatrixMultiplication.Foundation

variable {X Y Z : Type} {n r R : ℕ}

theorem enlarge {T : Tensor ℚ X Y Z} (h : Tensor.RankAtMost T r) (hr : r ≤ R) :
    Tensor.RankAtMost T R := by
  induction R,hr using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    obtain ⟨a,b,c,he⟩ := ih
    refine ⟨Fin.snoc a 0,Fin.snoc b 0,Fin.snoc c 0,?_⟩
    funext x y z
    rw [he, Fin.sum_univ_castSucc]
    simp [Tensor.rankOne]

variable [Fintype X] [Fintype Y] [Fintype Z]
omit [Fintype Z] in
theorem pick {T : Tensor ℚ X Y Z} (h : asymptoticRank T < (R:ℝ)) :
    ∃ k : ℕ, 0 < k ∧ Tensor.RankAtMost (Tensor.power T k) (R^k) := by
  have hex : ∃ j : ℕ, (tensorRank (Tensor.power T (j+1)):ℝ) ^ ((j+1:ℝ)⁻¹) < R := by
    by_contra! hn
    exact (not_le_of_gt h) (le_ciInf hn)
  obtain ⟨j,hj⟩ := hex
  have he := pow_le_pow_left₀ (by positivity) hj.le (j+1)
  rw [← Nat.cast_add_one, Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero _)] at he
  exact ⟨j+1,Nat.succ_pos _,enlarge (rankAtMost_tensorRank _) (by exact_mod_cast he)⟩

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem asLinear {T : Tensor ℚ X Y Z} (h : Tensor.RankAtMost (Tensor.power T n) r) :
    ∃ d : Table.Linear ℚ X Y Z n r, d.Represents T := by
  obtain ⟨a,b,c,he⟩ := h
  exact ⟨⟨a,b,c⟩,fun x y z => congrFun (congrFun (congrFun he x) y) z⟩

private theorem fits {A : Type} [Fintype A] (h : Fintype.card A ≤ R) (k : ℕ) :
    Nonempty ((Fin k → A) ↪ Fin (R^k)) :=
  Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.pow_le_pow_left h _)

/-- One index size k and one integer decomposition, fixed *before*
the repeated length and both arbitrary input arrays. -/
theorem integer_square {T : Tensor ℚ X Y Z} (h : asymptoticRank T < (R:ℝ))
    (hX : Fintype.card X ≤ R) (hY : Fintype.card Y ≤ R) (hZ : Fintype.card Z ≤ R) :
    ∃ k : ℕ, 0 < k ∧
      ∃ S : IntegerTable.Square (Fin k → X) (Fin k → Y) (Fin k → Z) (R^k),
        S.Valid (Table.lift T) := by
  obtain ⟨k,hk,hr⟩ := pick h
  obtain ⟨D,hD⟩ := asLinear hr
  obtain ⟨S,hS,_,_,_⟩ := IntegerTable.square hD
    (fits hX k).some (fits hY k).some (fits hZ k).some
  exact ⟨k,hk,S,hS⟩

end BOne.Rank
