import RP.SF167.Constants
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! Public prices in units of the physical cost. The visible caps depend on
priority. The internal cap permits refunds far above one row's exposure. -/
namespace R67.Auction
open Finset
noncomputable section
variable {I X : Type}

def ceiling : ℚ := refundCap*r
def tick : ℚ := ε / (10 * refundCap)
def budget : ℕ := (10^12)^3*2*2000000000002^2
theorem posE : 0 < ε := by norm_num [ε]
theorem leE : ε ≤ 1 := by norm_num [ε]
theorem posQ : 0 < quoteCap := by norm_num [quoteCap]
theorem posH : 0 < ceiling := mul_pos ref_pos r_pos
theorem posTick : 0 < tick := by norm_num [tick,refundCap,ε]
theorem p_le : p ≤ 1 := caps.2.2.2.le
theorem rQ : r ≤ quoteCap := by norm_num [r,quoteCap]
theorem QH : quoteCap ≤ ceiling := by norm_num [ceiling,refundCap,r,quoteCap]
theorem cap₂ : massCap ≤ 2 := by norm_num [massCap]

structure Desk (I : Type) where
  keys : Finset I
  y : I → ℚ
  positive : ∀ i ∈ keys, 0 < y i
  active : keys.Nonempty
  priority : I → Bool

structure Trade (I X : Type) where
  actual : X
  names : Finset I
  cost : ℚ

def pricesOK (m : Desk I) (s : I → ℚ) := ∀ i ∈ m.keys, 0 ≤ s i ∧ s i ≤ ceiling
def share (w : I → ℚ) (t : Trade I X) := ∑ i ∈ t.names, w i
def truncate (v : ℚ) := (⌊v/tick⌋₊ : ℚ)*tick

theorem truncate_ok {v : ℚ} (h : 0 ≤ v) :
    0 ≤ truncate v ∧ truncate v ≤ v ∧ v ≤ truncate v + tick := by
  have hp := posTick
  have hh := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg h hp.le))
  have hl := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (v/tick))
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hp.le,hh, by unfold truncate;linarith only [hl]⟩

namespace Desk
variable (m : Desk I)
def Y := ∑ i ∈ m.keys, m.y i
def size := m.keys.card
def step := ε/(2*(m.size : ℚ))
def tol := ε*m.Y/m.size
def rounds := budget*m.size
def fuel := (2*m.size+1)*m.rounds
def cap (i : I) := if m.priority i then r else quoteCap
def shown (s : I → ℚ) (i : I) := min (m.cap i) (s i)
def award (s : I → ℚ) (i : I) := max 0 (p*m.shown s i*m.y i-m.tol)
def revenue (s : I → ℚ) (t : Trade I X) := ∑ i ∈ t.names, s i*m.y i

theorem volume : 0 < m.Y := sum_pos m.positive m.active
theorem available : 0 < m.size := card_pos.mpr m.active
theorem size_pos : 0 < (m.size:ℚ) := by exact_mod_cast m.available
theorem size_one : (1:ℚ) ≤ m.size := by exact_mod_cast m.available
theorem step_pos : 0 < m.step := div_pos posE (mul_pos (by norm_num) m.size_pos)
theorem step_small : m.step ≤ ε := by
  unfold step
  rw [div_le_iff₀ (mul_pos (by norm_num : (0:ℚ)<2) m.size_pos)]
  exact le_mul_of_one_le_right posE.le (by linarith only [m.size_one])
theorem timing : m.step*m.size = ε/2 := by
  have := m.size_pos
  unfold step
  field_simp
theorem tol_eq : m.tol = 2*m.step*m.Y := by
  unfold tol step
  have := m.size_pos
  field_simp
theorem tol_pos : 0 < m.tol := div_pos (mul_pos posE m.volume) m.size_pos
theorem rounds_pos : 0 < m.rounds := Nat.mul_pos (by norm_num [budget]) m.available
theorem rounds_Q : 0 < (m.rounds:ℚ) := by exact_mod_cast m.rounds_pos
theorem duration : m.step*m.rounds*ε^2=refundCap^2 := by
  have := m.size_pos
  unfold step rounds
  norm_num [budget,ε,refundCap]
  field_simp
  norm_num
theorem cap_range (i : I) : r ≤ m.cap i ∧ m.cap i ≤ quoteCap := by
  unfold cap
  split <;> exact ⟨by first | rfl | exact rQ, by first | rfl | exact rQ⟩
theorem below {i : I} (hi : i ∈ m.keys) : m.y i ≤ m.Y :=
  single_le_sum (s:=m.keys) (f:=m.y) (fun j hj => (m.positive j hj).le) hi

def used (s : I → ℚ) (t : Trade I X) : Prop :=
  t.names ⊆ m.keys ∧ t.names.Nonempty ∧ 0 ≤ t.cost ∧
    (∀ i ∈ t.names, 0 < m.award s i) ∧ p*t.cost < ∑ i ∈ t.names, m.award s i

def tight (w : I → ℚ) := ∀ i ∈ m.keys, 0 ≤ w i ∧ w i ≤ refundCap*m.y i
def weights (v : I → ℚ) := ∀ i ∈ m.keys, 0 ≤ v i ∧ v i ≤ massCap
def account (s v w : I → ℚ) := ∑ i ∈ m.keys, p*(s i*m.y i-r*w i)*v i
def reply (s v w : I → ℚ) (B : ℚ) := m.weights v ∧ m.account s v w ≤ B+ε*m.Y

/-- The squared distance to a hidden center, with the constant subtracted. -/
def part (s w : I → ℚ) (i : I) := m.y i*(s i)^2 - 2*r*w i*s i
def pot (s w : I → ℚ) := ∑ i ∈ m.keys, m.part s w i

theorem boundary {w : I → ℚ} (hw : m.tight w) {i : I} (hi : i ∈ m.keys) :
    0 ≤ r*w i ∧ r*w i ≤ ceiling*m.y i := by
  have h := mul_le_mul_of_nonneg_left (hw _ hi).2 r_pos.le
  exact ⟨mul_nonneg r_pos.le (hw _ hi).1,by unfold ceiling;linarith only [h]⟩

theorem pot_bound {s w : I → ℚ} (hs : pricesOK m s) (hw : m.tight w) :
    -ceiling^2*m.Y ≤ m.pot s w := by
  rw [Y,mul_sum]
  apply sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_right (m.boundary hw hi).2 (hs _ hi).1
  have ht := mul_nonneg (m.positive i hi).le (sq_nonneg (ceiling-s i))
  unfold part
  linarith only [h,ht]

theorem start (w : I → ℚ) : m.pot (fun _ => 0) w = 0 := by simp [pot,part]
end Desk
end
end R67.Auction
