import OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile.Pairing

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! A second integral grading separates intervals of different lengths.
The output uses its own block number on each cut. There is no sign
test to justify on its unused padding coordinates. -/
variable {I J : Type} [Fintype I] [LinearOrder J] {W : Option I → Type}
variable (lab : ∀ i, W i → J) (G : ∀ i, W i → ℕ) (B : J → I → ℕ)

def gap (l : J) (i : I) (x : W (some i)) : ℤ :=
  2*(G (some i) x:ℤ) + 1 - 2*(B l i:ℤ)

def cut (l : J) : ∀ i, W i → ℤ
  | none,x => if l ≤ lab none x then
      -(2*(G none x:ℤ) + Fintype.card I - 2*↑(∑ i, B l i)) else 0
  | some i,x => if l ≤ lab (some i) x then gap G B l i x else 0

def penalty (l : J) (x : ∀ i, W i) (i : I) :=
  let q := gap G B l i (x (some i))
  (if l ≤ lab (some i) (x (some i)) then q else 0) -
  (if l ≤ lab none (x none) then q else 0)

theorem distribute (l : J) (x : ∀ i, W i)
    (he : ∑ i, G (some i) (x (some i)) = G none (x none)) :
    (∑ i, cut lab G B l i (x i)) = ∑ i, penalty lab G B l x i := by
  have hq : (∑ i, gap G B l i (x (some i))) =
      2*(G none (x none):ℤ) + Fintype.card I - 2*↑(∑ i, B l i) := by
    simp [gap,sum_sub_distrib,sum_add_distrib,←mul_sum,←Nat.cast_sum,he]
  rw [Fintype.sum_option]
  simp only [penalty,sum_sub_distrib,cut]
  split <;> simp only [*,sum_const_zero] <;> ring

def Ordered : Prop :=
  ∀ l i (x : W (some i)), l ≤ lab (some i) x ↔ B l i ≤ G (some i) x

omit [Fintype I] in
theorem sign (ho : Ordered lab G B) (l : J) (x : ∀ i, W i) (i : I) :
    0 ≤ penalty lab G B l x i ∧ (penalty lab G B l x i = 0 ↔
      (l ≤ lab (some i) (x (some i)) ↔ l ≤ lab none (x none))) := by
  simp only [penalty,gap,ho l i]
  by_cases h1 : B l i ≤ G (some i) (x (some i)) <;>
    by_cases h2 : l ≤ lab none (x none) <;> simp [h1,h2] <;> omega

variable [Fintype J]

def tags (i : Option I) (x : W i) := ∑ l, cut lab G B l i x

theorem cut_rule (ho : Ordered lab G B) (x : ∀ i, W i)
    (he : ∑ i, G (some i) (x (some i)) = G none (x none)) :
    0 ≤ ∑ i, tags lab G B i (x i) ∧ ((∑ i, tags lab G B i (x i)) = 0 ↔
      ∀ i, lab i (x i) = lab none (x none)) := by
  simp only [tags]
  rw [Finset.sum_comm]
  simp_rw [distribute lab G B _ x he]
  have hn (l : J) (i : I) := (sign lab G B ho l x i).1
  have hp (l) := sum_nonneg (s:=univ) (fun i _ => hn l i)
  refine ⟨sum_nonneg (fun l _ => hp l),?_⟩
  rw [sum_eq_zero_iff_of_nonneg (fun l _ => hp l)]
  constructor
  · intro hh s
    cases s with
    | none => rfl
    | some i =>
      have good l := (sign lab G B ho l x i).2.mp
        ((sum_eq_zero_iff_of_nonneg (fun i _ => hn l i)).mp (hh l (mem_univ _)) i (mem_univ _))
      exact le_antisymm ((good _).mp le_rfl) ((good _).mpr le_rfl)
  intro hh l _
  exact sum_eq_zero (fun i _ => (sign lab G B ho l x i).2.mpr (by rw [hh (some i)]))

end BOne.Filtration
