import Word3.Zero
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
Squared digit errors, not a single integer discrepancy, specify the accepted
records. The reduction from residues is valid for any modulus p > 2D, where D
bounds the absolute digit errors. No primality is used here.
-/

namespace Word3.Zero

abbrev Digits (d : ℕ) := Fin d → ℤ

variable {d : ℕ} {ι : Type*}

def errors (x y z : Digits d) : Digits d := fun i => x i + y i - z i

def score (a : Digits d) : ℕ := ∑ i, (a i).natAbs^2

def residues (p : ℕ) (a : Digits d) : Digits d := fun i => a i % (p : ℤ)

def centered (p D : ℕ) (a : Digits d) : Digits d :=
  fun i => if a i ≤ (D : ℤ) then a i else a i - p

theorem score_cast (a : Digits d) : (score a : ℤ) = ∑ i, a i ^ 2 := by
  simp only [score, Nat.cast_sum, Nat.cast_pow, Int.natAbs_sq]

theorem score_eq_zero_iff (a : Digits d) : score a = 0 ↔ ∀ i, a i = 0 := by
  rw [score, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

theorem score_le {D : ℕ} {a : Digits d} (ha : ∀ i, (a i).natAbs ≤ D) :
    score a ≤ d * D^2 := by
  unfold score
  calc
    _ ≤ ∑ _ : Fin d, D^2 := Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (ha i) _
    _ = _ := by simp

theorem centered_residues {p D : ℕ} (hp : 2*D < p) {a : Digits d}
    (ha : ∀ i, (a i).natAbs ≤ D) : centered p D (residues p a) = a := by
  funext i
  specialize ha i
  change (if a i % (p : ℤ) ≤ (D : ℤ) then a i % (p : ℤ) else a i % (p : ℤ) - p) = _
  by_cases h : 0 ≤ a i
  · rw [Int.emod_eq_of_lt h (by omega)]
    split <;> omega
  · have hm : a i % (p : ℤ) = a i + p := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm]
    split <;> omega

theorem score_eq_zero_iff_residues {p D : ℕ} (hp : 2*D < p) {a : Digits d}
    (ha : ∀ i, (a i).natAbs ≤ D) :
    score a = 0 ↔ residues p a = 0 := by
  rw [score_eq_zero_iff]
  constructor
  · intro h
    funext i
    simp [residues, h i]
  · intro h i
    have he := congrFun (centered_residues hp ha) i
    rw [h] at he
    simpa [centered] using he.symm

/-- A bound on distinct unprojected residue vectors already caps the scores. -/
theorem support_le {p D : ℕ} (hp : 2*D < p) {r : Finset ι} {a : ι → Digits d}
    (ha : ∀ i ∈ r, ∀ l, (a i l).natAbs ≤ D) :
    (r.image fun i => score (a i)).card ≤ (r.image fun i => residues p (a i)).card := by
  apply Finset.card_le_card_of_surjOn (fun x => score (centered p D x))
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨_, Finset.mem_image_of_mem _ hi, by dsimp; rw [centered_residues hp (ha i hi)]⟩

/-- The cell can be recovered using the rank argument's original residue cap.
    No bound on the number of records, or nonzero signed weights, is required. -/
theorem recoverPair_digits {p D K : ℕ} (hp : 2*D < p) {r : Finset ι}
    {e : ι → Digits d} (he : ∀ i ∈ r, ∀ l, (e i l).natAbs ≤ D)
    (hk : (r.image fun i => residues p (e i)).card ≤ K)
    {a b : ι → ℤ} {u v w : ℕ → ℤ}
    (hu : ∀ j ≤ 2*K, u j = moment r (fun i => score (e i)) (fun _ => 1) j)
    (hv : ∀ j ≤ K, v j = moment r (fun i => score (e i)) a j)
    (hw : ∀ j ≤ K, w j = moment r (fun i => score (e i)) b j) :
    recoverPair (d * D^2) K u v w =
      (∑ i ∈ r, if residues p (e i) = 0 then a i else 0,
       ∑ i ∈ r, if residues p (e i) = 0 then b i else 0) := by
  have ht (f : ι → ℤ) : atZero r (fun i => score (e i)) f =
      ∑ i ∈ r, if residues p (e i) = 0 then f i else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [score_eq_zero_iff_residues hp (he i hi)]
  rw [recoverPair_correct (fun i hi => score_le (he i hi)) ((support_le hp he).trans hk) hu hv hw,
    ht, ht]

end Word3.Zero
