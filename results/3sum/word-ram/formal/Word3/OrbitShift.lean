import Word3.OrbitSupplement

/-!
Convolution of the one-block moments across independent blocks. At an
arbitrary partial matrix, the conditional objective is a product of local
factors. The all-set and no-set cases are proved explicitly.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Orbit.Shifts
open Finset
open scoped BigOperators Classical

abbrev Shift (k : ℕ) := ShiftBits k × Tag k
abbrev Rows (I : Type*) (n k : ℕ) := I → Fin n → Shift k
abbrev Chosen (I : Type*) (n : ℕ) := Finset (I × Fin n)

variable {G I : Type*} [Fintype G] {k n : ℕ}
  (D : Design G k) (a : ℝ)

def localCount (s : Shift k) (t : Tag k) :=
  J (D.2 t) (D.2 (t+s.2)) (displacement D s.1)

def localCost (s : Shift k) := 𝔼 t : Tag k, a ^ localCount D s t

theorem local_average : (𝔼 s, localCost D a s) = moment a D := by
  rw [avg_pair]
  have h (y : ShiftBits k) :
      (𝔼 z : Tag k, localCost D a (y,z)) =
        𝔼 t : Tag k, 𝔼 u : Tag k, a^J (D.2 t) (D.2 u) (displacement D y) := by
    unfold localCost localCount
    rw [expect_comm]
    exact avg_congr fun t =>
      Fintype.expect_equiv (Equiv.addLeft t) _ _ (fun _ => rfl)
  rw [avg_congr h]
  exact (avg_rotate (fun (t u : Tag k) (y : ShiftBits k) =>
    a ^ J (D.2 t) (D.2 u) (displacement D y))).symm

theorem moment_positive (ha : 0 < a) : 0 < moment a D :=
  expect_pos (fun _ _ => expect_pos (fun _ _ => expect_pos (fun _ _ =>
    pow_pos ha _) univ_nonempty) univ_nonempty) univ_nonempty

def weight (g : Binary n) := ∑ i, if g i = 0 then 0 else 1

theorem weight_enumerator (n : ℕ) :
    (∑ g : Binary n, a ^ weight g) = (1+a)^n := by
  have h : (∑ x : ZMod 2, a^(if x=0 then 0 else 1:ℕ)) = 1+a := by
    rw [show (univ : Finset (ZMod 2)) = {0,1} by decide +kernel]
    simp [zero_ne_one]
  have he := Fintype.prod_sum (fun (_ : Fin n) (x : ZMod 2) => a^(if x=0 then 0 else 1:ℕ))
  simp only [h,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum] at he
  exact he.symm

variable [Fintype I] [DecidableEq I]

def totalCount (R : Rows I n k) (g : Binary n) (t : I → Tag k) :=
  ∑ i, localCount D (matrix (R i) g) (t i)

def objective (R : Rows I n k) :=
  ∑ g ∈ (univ.erase (0:Binary n)), a ^ weight g *
    (𝔼 t : I → Tag k, a ^ totalCount D R g t)

def settled (S : Chosen I n) (i : I) (g : Binary n) : Prop :=
  ∀ j : Fin n, g j ≠ 0 → (i,j) ∈ S

def term (S : Chosen I n) (R : Rows I n k) (g : Binary n) (i : I) :=
  if settled S i g then localCost D a (matrix (R i) g) else moment a D

def estimate (S : Chosen I n) (R : Rows I n k) :=
  ∑ g ∈ (univ.erase (0:Binary n)), a ^ weight g * ∏ i, term D a S R g i

def budget (I : Type*) [Fintype I] (n : ℕ) := (1+a)^n * (moment a D)^(Fintype.card I)

theorem budget_pos (ha : 0 < a) (I : Type*) [Fintype I] (n : ℕ) :
    0 < budget D a I n := mul_pos (pow_pos (by positivity) _) (pow_pos (moment_positive D a ha) _)

theorem final_estimate (R : Rows I n k) : estimate D a univ R = objective D a R := by
  apply sum_congr rfl
  intro g _
  congr 1
  have he := avg_prod (fun i (t : Tag k) => a ^ localCount D (matrix (R i) g) t)
  simp only [prod_pow_eq_pow_sum] at he
  simp only [term,settled,mem_univ,implies_true,ite_true,localCost,totalCount]
  exact he.symm

omit [DecidableEq I] in
theorem start_estimate (ha : 0 < a) (R : Rows I n k) :
    estimate D a ∅ R ≤ budget D a I n := by
  have he (g : Binary n) (hg : g ≠ 0) (i : I) : ¬settled ∅ i g := by
    intro hh
    exact hg (funext fun j => by
      by_contra hn
      exact notMem_empty _ (hh j hn))
  unfold estimate budget
  rw [← weight_enumerator, sum_mul]
  have hu : (∑ g ∈ univ.erase (0:Binary n), a ^ weight g * moment a D ^ Fintype.card I) ≤
      ∑ g : Binary n, a ^ weight g * moment a D ^ Fintype.card I :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun i _ _ => mul_nonneg (pow_nonneg ha.le _) (pow_nonneg (moment_positive D a ha).le _))
  apply le_trans _ hu
  refine le_of_eq (sum_congr rfl fun g hg => ?_)
  simp only [term,he g (mem_erase.mp hg).1,ite_false,prod_const,card_univ]

theorem objective_nonneg (ha : 0 ≤ a) (R : Rows I n k) : 0 ≤ objective D a R :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg ha _) (avg_nonneg fun _ => pow_nonneg ha _)

end Word3.Orbit.Shifts
