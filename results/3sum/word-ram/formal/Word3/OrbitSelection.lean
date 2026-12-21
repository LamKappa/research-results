import Word3.OrbitConditional

/-!
The conditional objective is the sum of two normalized costs. Each choice
of one block-coefficient can only decrease this sum if it minimizes the
new conditional cost.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Orbit.Shifts
open Finset
open scoped Classical BigOperators

variable {G I : Type*} [Fintype G] [Fintype I] {k n : ℕ} (D : Design G k)

def score (S : Chosen I n) (R : Rows I n k) :=
  estimate D (1/2) S R / budget D (1/2) I n + estimate D 2 S R / budget D 2 I n

theorem score_start (R : Rows I n k) : score D ∅ R ≤ 2 := by
  have hl := (div_le_one (budget_pos D (1/2) (by norm_num) I n)).mpr
    (start_estimate D (1/2) (by norm_num) R)
  have hh := (div_le_one (budget_pos D 2 (by norm_num) I n)).mpr
    (start_estimate D 2 (by norm_num) R)
  unfold score
  linarith only [hl,hh]

variable [DecidableEq I]

theorem score_mean (S : Chosen I n) (R : Rows I n k)
    (i : I) (j : Fin n) (h : (i,j) ∉ S) :
    (𝔼 v : Shift k, score D (insert (i,j) S) (write R i j v)) = score D S R := by
  unfold score
  rw [expect_add_distrib,←expect_div,←expect_div,
    estimate_update D _ S R i j h,estimate_update D _ S R i j h]

theorem score_step (S : Chosen I n) (R : Rows I n k)
    (i : I) (j : Fin n) (h : (i,j) ∉ S) (v : Shift k)
    (hv : ∀ w, score D (insert (i,j) S) (write R i j v) ≤
        score D (insert (i,j) S) (write R i j w)) :
    score D (insert (i,j) S) (write R i j v) ≤ score D S R := by
  rw [←score_mean D S R i j h]
  exact le_expect univ_nonempty (fun w _ => hv w)

def Simultaneous (R : Rows I n k) : Prop :=
  objective D (1/2) R ≤ 2 * ((3/2:ℝ)^n * moment (1/2) D ^ Fintype.card I) ∧
  objective D 2 R ≤ 2 * ((3:ℝ)^n * moment 2 D ^ Fintype.card I)

theorem score_result (R : Rows I n k) (h : score D univ R ≤ 2) : Simultaneous D R := by
  have hp := budget_pos D (1/2) (by norm_num) I n
  have hq := budget_pos D 2 (by norm_num) I n
  have hf := div_nonneg (objective_nonneg D (1/2) (by norm_num) R) hp.le
  have hg := div_nonneg (objective_nonneg D 2 (by norm_num) R) hq.le
  unfold score at h
  rw [final_estimate,final_estimate] at h
  have h1 := (div_le_iff₀ hp).mp ((le_add_of_nonneg_right hg).trans h)
  have h2 := (div_le_iff₀ hq).mp ((le_add_of_nonneg_left hf).trans h)
  unfold budget at h1 h2
  rw [show (1:ℝ)+1/2 = 3/2 by norm_num] at h1
  rw [show (1:ℝ)+2 = 3 by norm_num] at h2
  exact ⟨h1,h2⟩

end Word3.Orbit.Shifts
