import Word3.OrbitInteger

/-!
A finite comparison algorithm for (27). Candidates and cell order are
explicit lists, so tie-breaking does not need an optimization oracle.
All score comparisons in the selection algorithm are on natural numbers.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Orbit.Shifts
open Finset
open scoped Classical BigOperators

variable {G I : Type*} [Fintype G] [Fintype I] {k n : ℕ} (D : Design G k)

def scoreNat (S : Chosen I n) (R : Rows I n k) : ℕ :=
  estimateNat D false S R * (prior D true)^Fintype.card I +
  estimateNat D true S R * (prior D false)^Fintype.card I

private theorem scaled (b : Bool) (S : Chosen I n) (R : Rows I n k) :
    (3:ℝ)^n * (prior D b:ℝ)^Fintype.card I *
      (estimate D (base b) S R / budget D (base b) I n) = estimateNat D b S R := by
  rw [←mul_div_assoc,div_eq_iff (budget_pos D _ (base_pos b) I n).ne',
      estimateNat_real,prior_real,←budget_unit b n]
  unfold budget
  rw [mul_pow]
  ring

theorem scoreNat_exact (S : Chosen I n) (R : Rows I n k) :
    (scoreNat D S R:ℝ) =
    (3:ℝ)^n * (prior D false:ℝ)^Fintype.card I * (prior D true:ℝ)^Fintype.card I * score D S R := by
  unfold scoreNat score
  push_cast
  rw [←scaled,←scaled]
  change _ * _ * (estimate D (1/2) S R / budget D (1/2) I n) * _ +
    (_ * _) * (estimate D 2 S R / budget D 2 I n) * _ = _
  ring

theorem score_le {S U : Chosen I n} {R Q : Rows I n k} (h : scoreNat D S R ≤ scoreNat D U Q) :
    score D S R ≤ score D U Q := by
  have hc : (scoreNat D S R:ℝ) ≤ scoreNat D U Q := Nat.cast_le.mpr h
  rw [scoreNat_exact,scoreNat_exact] at hc
  have h0 := prior_pos D false
  have h1 := prior_pos D true
  exact (mul_le_mul_iff_right₀ (by positivity)).mp hc

def least {V : Type*} (f : V → ℕ) (x : V) : List V → V
  | [] => x
  | y :: ys => least f (if f y < f x then y else x) ys

theorem least_le {V : Type*} (f : V → ℕ) (x : V) (L : List V) :
    f (least f x L) ≤ f x ∧ ∀ y ∈ L, f (least f x L) ≤ f y := by
  induction L generalizing x with
  | nil => simp [least]
  | cons y ys ih =>
    let u := if f y < f x then y else x
    have h1 : f u ≤ f x := by unfold u; split <;> omega
    have h2 : f u ≤ f y := by unfold u; split <;> omega
    rw [least]
    exact ⟨(ih u).1.trans h1,fun z hz => (List.mem_cons.mp hz).elim
      (fun he => he.symm ▸ (ih u).1.trans h2) (fun h => (ih u).2 z h)⟩

variable [DecidableEq I]

def trial (S : Chosen I n) (R : Rows I n k) (i : I) (j : Fin n) (v : Shift k) : ℕ :=
  scoreNat D (insert (i,j) S) (write R i j v)

def execute (candidates : List (Shift k)) : List (I × Fin n) → Rows I n k
  | [] => 0
  | (i,j) :: rest =>
    let R := execute candidates rest
    let v := least (trial D rest.toFinset R i j) 0 candidates
    write R i j v

theorem execute_bound (candidates : List (Shift k)) (hc : ∀ v, v ∈ candidates)
    (L : List (I × Fin n)) (hL : L.Nodup) :
    score D L.toFinset (execute D candidates L) ≤ 2 := by
  induction L with
  | nil => simpa only [List.toFinset_nil,execute] using score_start D (0 : Rows I n k)
  | cons x xs ih =>
    obtain ⟨i,j⟩ := x
    obtain ⟨hn,hr⟩ := List.nodup_cons.mp hL
    let R := execute D candidates xs
    let v := least (trial D xs.toFinset R i j) 0 candidates
    rw [List.toFinset_cons,execute]
    refine (score_step D xs.toFinset R i j (by simpa using hn) v ?_).trans (ih hr)
    intro w
    exact score_le D ((least_le (trial D xs.toFinset R i j) 0 candidates).2 w (hc w))

theorem execute_correct (candidates : List (Shift k)) (hc : ∀ v, v ∈ candidates)
    (L : List (I × Fin n)) (hL : L.Nodup) (hall : ∀ x, x ∈ L) :
    Simultaneous D (execute D candidates L) := by
  apply score_result
  have he : L.toFinset = univ := by ext x; simp [hall x]
  rw [←he]
  exact execute_bound D candidates hc L hL

def chosen (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) : Rows I n k :=
  execute D univ.toList univ.toList

theorem chosen_bound (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    Simultaneous D (chosen D I n) :=
  execute_correct D _ (fun _ => by simp) _ (nodup_toList _) (fun _ => by simp)

end Word3.Orbit.Shifts
