import RP.SF167.BadgeMenu

/-! C21 fixed public levels. Adapted from R67.Sweep (v3 Limits). -/
namespace R65.Supply.Grades
noncomputable section
open Finset R67

/-- Public constants for the finite family. k is indexed by the inverse
exposure cutoff n, while visits is the total number of levels of the sweep. -/
def visits : ℕ := 10^24
def arity (n : ℕ) := Badge.quota visits n + 1
def horizonAt (n : ℕ) := 10^9*(n+1)*arity n*visits^3
def cutoffAt (n : ℕ) := horizonAt n * 2^(2*horizonAt n)
def seatsAt (n : ℕ) := 25*cutoffAt n
def limitAt (n : ℕ) := 2^(seatsAt n+3)*visits
def indexAt : ℕ → ℕ
  | 0 => 2
  | j+1 =>
    let n := indexAt j
    max (2*n) (limitAt n)

theorem positive : 0 < visits := by norm_num [visits]

theorem step_up (j : ℕ) : 2*indexAt j ≤ indexAt (j+1) ∧
    limitAt (indexAt j) ≤ indexAt (j+1) := ⟨le_max_left ..,le_max_right ..⟩
theorem index_low (j : ℕ) : 2 ≤ indexAt j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => have := (step_up j).1;omega
theorem ascending : StrictMono indexAt :=
  strictMono_nat_of_lt_succ fun i => by
    have := (step_up i).1
    have := index_low i
    omega

/-- A kernel-checked definition with its equality proof. The evaluator uses
the finite supremum. Reduction in unrelated proof goals stops at the wrapper. -/
opaque bound (f : ℕ → ℕ) : {x : ℕ // x=(range visits).sup (fun j => f (indexAt j))} :=
  ⟨_,rfl⟩
def maximum (f : ℕ → ℕ) := (bound f).val
theorem maximum_eq (f : ℕ → ℕ) :
    maximum f=(range visits).sup (fun j => f (indexAt j)) := (bound f).property

theorem value_preserved (f : ℕ → ℕ) : maximum f=
    Classical.choose (show ∃ x,x=(range visits).sup (fun j => f (indexAt j)) from ⟨_,rfl⟩) :=
  (maximum_eq _).trans (Classical.choose_spec (show ∃ x,x=(range visits).sup
    (fun j => f (indexAt j)) from ⟨_,rfl⟩)).symm
theorem maximum_bound (f : ℕ → ℕ) {j : ℕ} (hj : j < visits) :
    f (indexAt j) ≤ maximum f := by
  rw [maximum_eq]
  exact le_sup (f:=fun i => f (indexAt i)) (mem_range.mpr hj)

def width (_ : Unit := ()) : ℕ := maximum arity + 1
theorem width_pos : 0 < width := Nat.succ_pos _
theorem width_upper {j : ℕ} (hj : j < visits) : arity (indexAt j) ≤ width :=
  (maximum_bound _ hj).trans (Nat.le_succ _)

def reach (_ : Unit := ()) : ℕ := maximum limitAt + 1
def seats (_ : Unit := ()) : ℕ := maximum seatsAt + 1
def inv (_ : Unit := ()) : ℕ := maximum id + 1
theorem arity_pos (n : ℕ) : 0 < arity n := Nat.succ_pos _
theorem size_pos (n : ℕ) : 0 < horizonAt n := by
  have ha := arity_pos n
  have hp := positive
  unfold horizonAt
  positivity
theorem many (n : ℕ) : 0 < seatsAt n :=
  Nat.mul_pos (by decide) (Nat.mul_pos (size_pos n) (pow_pos (by decide) _))
theorem reach_pos (n : ℕ) : 0 < limitAt n :=
  Nat.mul_pos (pow_pos (by decide) _) positive

/-- Maximum before selecting a common cutoff or any particular owner. -/
def mStar : ℕ := maximum cutoffAt
theorem mStar_eq : mStar = (range visits).sup (fun j =>
    horizonAt (indexAt j) * 2^(2*horizonAt (indexAt j))) := maximum_eq _

theorem cutoff_bound {j : ℕ} (hj : j < visits) {i : ℕ}
    (hi : i ≤ 2*horizonAt (indexAt j)) :
    horizonAt (indexAt j) * 2^i ≤ mStar :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) hi)).trans
    (maximum_bound cutoffAt hj)

theorem seats_pos : 0 < seats := Nat.succ_pos _

theorem seats_bound {j : ℕ} (hj : j < visits) :
    25*cutoffAt (indexAt j) < seats := Nat.lt_succ_of_le (maximum_bound seatsAt hj)

theorem mStar_from {j : ℕ} (hj : j < visits) : 0 < mStar :=
  lt_of_lt_of_le (Nat.mul_pos (size_pos (indexAt j)) (pow_pos (by decide : 0<2) _))
    (maximum_bound cutoffAt hj)

theorem mStar_pos : 0 < mStar := mStar_from positive

/-- Group-size cutoff and joint registration budget. -/
def length (a : ℕ) : ℕ := visits*(a+1)
def groups (a : ℕ) : ℕ := length a ^ (length a+1)
def roots (a : ℕ) : ℕ := groups a * a

theorem groups_pos (a : ℕ) : 0 < groups a :=
  pow_pos (Nat.mul_pos positive (Nat.succ_pos _)) _

end
end R65.Supply.Grades
