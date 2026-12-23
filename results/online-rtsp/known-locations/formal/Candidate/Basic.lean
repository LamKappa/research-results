import Std

/-! Known information, directed legs, release snapshots and service-order clocks.
    Locations are labelled, so different labels may be at distance zero. -/
namespace OnlineRTSP

abbrev Site (n : Nat) := Option (Fin n)
abbrev Calendar (n : Nat) := Fin n → Rat

structure Data (n : Nat) where
  dist : Site n → Site n → Rat
  work : Fin n → Rat
  diag : ∀ x, dist x x = 0
  symm : ∀ x y, dist x y = dist y x
  nonneg : ∀ x y, 0 ≤ dist x y
  tri : ∀ x y z, dist x z ≤ dist x y + dist y z
  work_nonneg : ∀ i, 0 ≤ work i

variable {n : Nat}

def Released (r : Calendar n) (t : Rat) (i : Fin n) : Option Rat :=
  if r i ≤ t then some (r i) else none

def SameUntil (r r' : Calendar n) (t : Rat) : Prop :=
  ∀ i, Released r t i = Released r' t i

theorem SameUntil.mono {r r' : Calendar n} {s t : Rat}
    (h : SameUntil r r' t) (le : s ≤ t) : SameUntil r r' s := by
  intro i
  specialize h i
  unfold Released at *
  split <;> split <;> split at h <;> split at h <;> grind

def half (d : Data n) : Site n → Rat
  | none => 0
  | some i => d.work i / 2

def shifted (d : Data n) (r : Calendar n) : Calendar n :=
  fun i => r i + half d (some i)

theorem shift_causal (d : Data n) {r r' : Calendar n} {t : Rat}
    (h : SameUntil r r' t) : SameUntil (shifted d r) (shifted d r') t := by
  intro i
  have hw := d.work_nonneg i
  specialize h i
  simp only [Released, shifted, half] at *
  split at h <;> split at h <;> grind

/-- A leg includes the nonpreemptive service at its destination. -/
def finish (d : Data n) (r : Calendar n) (x : Site n) (t : Rat) : List (Fin n) → Rat
  | [] => t + d.dist x none
  | i :: is => finish d r (some i) (max (t + d.dist x (some i)) (r i) + d.work i) is

/-- At a serviced leaf, the shadow clock reads the service midpoint.
    These legs count exit and entry separately. Distinctness of endpoints
    when interpreting a simple order as a metric tour is proved separately. -/
def leafFinish (d : Data n) (r : Calendar n) (x : Site n) (s : Rat) : List (Fin n) → Rat
  | [] => s + half d x + d.dist x none
  | i :: is => leafFinish d r (some i)
      (max (s + half d x + d.dist x (some i) + half d (some i)) (shifted d r i)) is

theorem finish_at_midpoint (d : Data n) (r : Calendar n)
    (xs : List (Fin n)) (x : Site n) (s : Rat) :
    leafFinish d r x s xs = finish d r x (s + half d x) xs := by
  induction xs generalizing x s with
  | nil => rfl
  | cons i is ih =>
    rw [leafFinish, finish, ih]
    congr 1
    simp only [shifted, half, Rat.max_def]
    grind

theorem same_closed_cost (d : Data n) (r : Calendar n) (xs : List (Fin n)) :
    leafFinish d r none 0 xs = finish d r none 0 xs := by
  simpa [half, Rat.add_zero] using finish_at_midpoint d r xs none 0

end OnlineRTSP
