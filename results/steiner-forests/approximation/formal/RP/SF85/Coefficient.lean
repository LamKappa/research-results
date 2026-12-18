import RP.SF85.MarketGrid

/-! Uniform sizes of original prices, public awards and actual credits. -/
namespace R85
open Finset
structure Narrow (d : ℕ) (B x : ℚ) : Prop where
  exact : OnGrid d x
  norm : |x| ≤ B

namespace Narrow
variable {d e : ℕ} {b a x y : ℚ}

theorem relax (hx : Narrow d a x) (h : d ∣ e) (hb : a ≤ b) : Narrow e b x :=
  ⟨hx.exact.lift h,hx.norm.trans hb⟩

theorem increase (hx : Narrow d a x) (h : a ≤ b) : Narrow d b x :=
  hx.relax dvd_rfl h

theorem embed (hx : Narrow d a x) (k : ℕ) : Narrow (d*k) a x :=
  hx.relax (Nat.dvd_mul_right ..) le_rfl

theorem add (hx : Narrow d a x) (hy : Narrow d b y) : Narrow d (a+b) (x+y) :=
  ⟨hx.exact.add hy.exact,(abs_add_le ..).trans (add_le_add hx.norm hy.norm)⟩
theorem neg (hx : Narrow d a x) : Narrow d a (-x) := ⟨hx.exact.neg,by rw [abs_neg];exact hx.norm⟩

theorem scale (hx : Narrow d a x) (hy : Narrow e 2 y) : Narrow (d*e) (2*a) (y*x) := by
  have h := hy.exact.mul hx.exact
  rw [Nat.mul_comm] at h
  refine ⟨h,?_⟩
  rw [abs_mul]
  exact mul_le_mul hy.norm hx.norm (abs_nonneg _) (by norm_num)

theorem zero (d : ℕ) (h : 0 ≤ a) : Narrow d a 0 := ⟨OnGrid.zero _,by simpa using h⟩
theorem one (d : ℕ) (h : 1 ≤ a) : Narrow d a 1 := ⟨OnGrid.one _,by simpa using h⟩
theorem from_nn (h : OnGrid d x) (h0 : 0 ≤ x) (h1 : x ≤ a) : Narrow d a x :=
  ⟨h,by rw [abs_of_nonneg h0];exact h1⟩

end Narrow

/-- One layer of constant multipliers suffices for the explicit LP.
This common multiple need not be minimal. -/
def layer : ℕ := 24999750000000000000

lemma fixed_prices :
    Narrow layer 2 k ∧ Narrow layer 2 haltWeight ∧ Narrow layer 2 (2*u) ∧
    Narrow layer 2 (quoteSlack*k) ∧ Narrow layer 2 (-J) ∧ Narrow layer 2 compErr := by
  have build (x : ℚ) (z : ℤ) (hx : x * layer = z) (hb : |x| ≤ 2) : Narrow layer 2 x :=
    ⟨⟨z,hx⟩,hb⟩
  refine ⟨build _ 8721108698040900000 ?_ ?_, build _ 9653000000000000000 ?_ ?_,
    build _ 32557282603918200000 ?_ ?_,build _ 784899782823681 ?_ ?_,
    build _ (-21390548342377500000) ?_ ?_,build _ 24999750000000 ?_ ?_⟩ <;>
    norm_num [layer,haltWeight,Δ,k,u,z,J,compErr,ε,quoteSlack]
end R85
