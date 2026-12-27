import Candidate.Offline2087.Residual

/-! Fixed branches of equations (5) and (9). The assignment is chosen
at the continuous point and held fixed throughout rounding. -/
namespace Offline2087.Price
open Offline2087.Tail (g p q cov high)
abbrev Choice := Nat → Bool

def latePiece (i j : Nat) (X Y : Vector3) :=
  if j<i then g*xy X Y j else 0
def C (i : Nat) (X Y : Vector3) := sum3 (fun j => latePiece i j X Y)
def earlyPiece (i j : Nat) (X Y : Vector3) :=
  if j<i then 0 else g*xy X Y j
def B (i : Nat) (X Y : Vector3) := sum3 (fun j => earlyPiece i j X Y)
def award (i k j : Nat) (X : Vector3) :=
  if j<i ∧ k≤j then residual k X * X j else 0
def quote (i k l : Nat) (X Y : Vector3) :=
  B i X Y + g*sum3 (fun j => max (award i k j X) (award i l j Y)) -
    (1+B i X Y-C i X Y)*(2-residual k X-residual l Y)/2

def positive (i k : Nat) (take : Choice) (X Y : Vector3) (j : Nat) :=
  if j<i then (if k≤j ∧ take j then (2*g)*X j else 0) else g*xy X Y j
def sizeOfPiece (i k : Nat) (take : Choice) (j : Nat) :=
  if j<i then (if k≤j ∧ take j then (2*g)*(1/30) else 0) else g*(1/30)
def flip (take : Choice) : Choice := fun j => !(take j)
def H (i k : Nat) (take : Choice) (X Y : Vector3) := sum3 (positive i k take X Y)
def term9 (i k l : Nat) (take : Choice) (X Y : Vector3) :=
  C i X Y-1+(residual k X*(1+H i k take X Y-C i X Y) +
    residual l Y*(1+H i l (flip take) Y X-C i X Y))/2

theorem charge_piece (i k l j : Nat) (take : Choice) (X Y : Vector3) :
    residual k X * positive i k take X Y j +
    residual l Y * positive i l (flip take) Y X j =
      (residual k X+residual l Y)*earlyPiece i j X Y +
        2*g*(if take j then award i k j X else award i l j Y) := by
  have e : xy Y X j = xy X Y j := by unfold xy;grind
  unfold positive flip earlyPiece award
  rw [e]
  cases h : take j <;> simp only [Bool.not_true,Bool.not_false] <;> grind

theorem equation9 (i k l : Nat) (take : Choice) (X Y : Vector3) :
    term9 i k l take X Y =
      B i X Y + g*sum3 (fun j => if take j then award i k j X else award i l j Y) -
      (1+B i X Y-C i X Y)*(2-residual k X-residual l Y)/2 := by
  have t₀ := charge_piece i k l 0 take X Y
  have t₁ := charge_piece i k l 1 take X Y
  have t₂ := charge_piece i k l 2 take X Y
  simp only [term9,B,H,sum3]
  grind

theorem fixed_lower (i k l : Nat) (take : Choice) (X Y : Vector3) :
    term9 i k l take X Y ≤ quote i k l X Y := by
  have w (j : Nat) : (if take j then award i k j X else award i l j Y) ≤
      max (award i k j X) (award i l j Y) := by grind
  have s : sum3 (fun j => if take j then award i k j X else award i l j Y) ≤
      sum3 (fun j => max (award i k j X) (award i l j Y)) := by
    have := w 0; have := w 1;have := w 2;unfold sum3;grind
  have a := Rat.mul_le_mul_of_nonneg_left s (show 0 ≤ g by decide +kernel)
  rw [equation9,quote];grind

def selectWinner (i k l : Nat) (X Y : Vector3) : Choice :=
  fun j => decide (award i l j Y ≤ award i k j X)

theorem fixed_exact (i k l : Nat) (X Y : Vector3) :
    term9 i k l (selectWinner i k l X Y) X Y = quote i k l X Y := by
  have e : (fun j => if selectWinner i k l X Y j then award i k j X else award i l j Y) =
      (fun j => max (award i k j X) (award i l j Y)) := by
    funext j
    simp only [selectWinner,decide_eq_true_eq];grind
  rw [equation9,e,quote]

theorem width_pair (i k l : Nat) (take : Choice) :
    sum3 (sizeOfPiece i k take)+sum3 (sizeOfPiece i l (flip take)) ≤ 2*(3*g)/30 := by
  have each (j : Nat) : sizeOfPiece i k take j + sizeOfPiece i l (flip take) j ≤ 2*g/30 := by
    unfold sizeOfPiece flip g
    cases h : take j <;> simp only [Bool.not_true,Bool.not_false] <;> grind
  have := each 0;have := each 1;have := each 2
  unfold sum3;grind

theorem positive_signal (i k : Nat) (take : Choice) {e : Law} {X Y : Column}
    (hx : Agrees e X) (hy : Agrees e Y) :
    Signal e (fun s => H i k take (roll X s) (roll Y s))
      (H i k take (values X) (values Y)) (sum3 (sizeOfPiece i k take)) := by
  apply Signal.sum (f:=fun s => positive i k take (roll X s) (roll Y s))
  intro j hj
  unfold sizeOfPiece positive
  by_cases n : j<i
  · simp only [ite_eq_left n]
    by_cases b : k ≤ j ∧ take j
    · simp only [ite_eq_left b]
      exact (Signal.ofRoll hx _ hj).scale (by decide +kernel)
    · simp only [ite_eq_right b]
      exact Signal.zero e
  · simp only [ite_eq_right n]
    exact (Signal.ofMax hx hy _ hj).scale (by decide +kernel)

theorem late_signal (i : Nat) {e : Law} {X Y : Column} (hx : Agrees e X) (hy : Agrees e Y) :
    Signal e (fun s => C i (roll X s) (roll Y s))
      (C i (values X) (values Y)) (sum3 (fun j => if j<i then g*(1/30) else 0)) := by
  apply Signal.sum (f:=fun s j => latePiece i j (roll X s) (roll Y s))
  intro j hj
  unfold latePiece
  by_cases n : j<i
  · simp only [ite_eq_left n];exact (Signal.ofMax hx hy _ hj).scale (by decide +kernel)
  · simp only [ite_eq_right n];exact Signal.zero e

theorem late_cap (i : Nat) (X Y : Column) : C i (values X) (values Y) ≤ 1 := by
  have step (j : Nat) : latePiece i j (values X) (values Y) ≤ g := by
    have := (value_unit X j).2
    have := (value_unit Y j).2
    unfold latePiece xy g
    grind
  have := step 0;have := step 1;have := step 2
  have b : 3*g ≤ 1 := by decide +kernel
  unfold C sum3;grind

end Offline2087.Price
