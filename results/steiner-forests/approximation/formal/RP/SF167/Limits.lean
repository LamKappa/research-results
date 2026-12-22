import RP.SF167.Ordering
namespace R67.Sweep
noncomputable section
open Finset

/-- Public constants for the finite family. k is indexed by the inverse
exposure cutoff n, while visits is the total number of levels of the sweep. -/
def visits := periods
def arity (n : ℕ) := Badge.quota visits n + 1
def horizonAt (n : ℕ) := 10^9*(n+1)*arity n*visits^3
def seatsAt (n : ℕ) := 25*horizonAt n * 2^(2*horizonAt n)
def limitAt (n : ℕ) := 2^(seatsAt n+3)*visits
def indexAt : ℕ → ℕ
  | 0 => 2
  | j+1 =>
    let n := indexAt j
    max (2*n) (limitAt n)

theorem positive : 0 < visits := by unfold visits periods;decide
theorem sweep_mass : (visits:ℚ)*ε=1 := by norm_num [visits,periods,ε]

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
  Nat.mul_pos (Nat.mul_pos (by decide) (size_pos n)) (pow_pos (by decide) _)
theorem reach_pos (n : ℕ) : 0 < limitAt n :=
  Nat.mul_pos (pow_pos (by decide) _) positive

end
end R67.Sweep
