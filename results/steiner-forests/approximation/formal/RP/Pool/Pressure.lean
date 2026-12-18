import RP.Receipt.NoMoney
namespace Rates
open Finset
/-- A public price in a fixed table of named requests. The row relation is directed. -/
structure Pool (I : Type) where
  keys : Finset I
  eligible : Finset I
  links : I → I → Bool
  y : I → ℚ
  x : I → ℚ
  s : I → ℚ

namespace Pool
variable {I : Type} [DecidableEq I] {A B S : Finset I} {i j : I}
    (b : Pool I)
structure Sound : Prop where
  sub : b.eligible ⊆ b.keys
  positive : ∀ i ∈ b.keys,0 < b.y i
  fits : ∀ i ∈ b.keys,0 < b.x i ∧ b.x i ≤ 2
  prices : ∀ i ∈ b.keys,0 ≤ b.s i ∧ b.s i ≤ J

def touched (i : I) := b.keys.filter fun j => j ≠ i ∧ b.links i j=true
def outside (S : Finset I) (j : I) := if j ∈ S then 0 else offer (b.s j)
def charge (S : Finset I) (i : I) :=
  ∑ j ∈ b.touched i, b.outside S j * b.y j
def load (S : Finset I) (i : I) := b.charge S i / b.y i
def budget (i : I) := b.s i-u (b.s i)
def step (S : Finset I) := S.filter fun i => b.load S i ≤ b.budget i

/-- Explicit table of survivors. Each round scans the current table and
deletes all failed rows, keeping ties. -/
def loop (S : Finset I) : ℕ → Finset I
  | 0 => S
  | n+1 => b.step (loop S n)
def active := b.loop b.eligible b.eligible.card

theorem step_sub (S : Finset I) : b.step S ⊆ S := filter_subset ..
theorem loop_sub (S : Finset I) (n : ℕ) : b.loop S n ⊆ S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact (b.step_sub _).trans ih
theorem active_sub : b.active ⊆ b.eligible := b.loop_sub .. 

theorem stop_or_small (S : Finset I) (n : ℕ) :
    b.step (b.loop S n) = b.loop S n ∨ (b.loop S n).card+n ≤ S.card := by
  induction n with
  | zero => right;rfl
  | succ n ih =>
    rw [loop]
    rcases ih with he|hh
    · left; rw [he,he]
    by_cases he : b.step (b.loop S n) = b.loop S n
    · left; rw [he,he]
    have ht := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨b.step_sub _,he⟩)
    right; omega

theorem settled : b.step b.active=b.active := by
  rcases b.stop_or_small b.eligible b.eligible.card with h|h
  · exact h
  have h0 : b.active=∅ := card_eq_zero.mp (by unfold active;omega)
  rw [h0]
  simp [step]

theorem stays (hi : i ∈ b.active) : b.load b.active i ≤ b.budget i :=
  (mem_filter.mp (show i ∈ b.step b.active from by rwa [b.settled])).2

theorem available_nn (S : Finset I) (i : I) : 0 ≤ b.outside S i := by
  unfold outside
  split
  · exact le_rfl
  exact ononneg _
theorem antitone (hab : A ⊆ B) (i : I) : b.outside B i ≤ b.outside A i := by
  by_cases h : i ∈ B
  · rw [outside,ite_eq_left h]
    exact b.available_nn ..
  simp only [outside,ite_eq_right h,ite_eq_right (show i ∉ A from fun hi => h (hab hi))]
  exact le_rfl
end Pool
end Rates
