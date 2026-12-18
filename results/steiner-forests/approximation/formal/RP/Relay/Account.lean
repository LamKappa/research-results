import RP.Relay.Constants
/-! A finite market. All entries used in the time updates are public.
The weight vector of a true comparison occurs only in estimates. -/
namespace Relay
open Finset

variable {I X : Type}

structure Desk (I : Type) where
  keys : Finset I
  y : I → ℚ
  positive : ∀ i ∈ keys, 0 < y i
  active : keys.Nonempty
  far : I → Bool

structure Trade (I X : Type) where
  actual : X
  names : Finset I
  cost : ℚ

def pricesOK (m : Desk I) (s : I → ℚ) := ∀ i ∈ m.keys, 0 ≤ s i ∧ s i ≤ J

theorem eps_pos : 0 < ε := by norm_num [ε]
theorem eps_small : ε ≤ 1 := by norm_num [ε]
theorem eps_J : ε ≤ J := by norm_num [ε,J,p,r]

namespace Desk
variable (m : Desk I)

def Y := ∑ i ∈ m.keys, m.y i
def size := m.keys.card
def step := ε/(2*(m.size : ℚ))
def tol := ε*m.Y/m.size
def rounds := ((10^12)^3*2)*m.size
def fuel := (m.size+1)*m.rounds

theorem volume : 0 < m.Y :=
  sum_pos m.positive m.active

theorem available : 0 < m.size := card_pos.mpr m.active

theorem size_pos : 0 < (m.size:ℚ) := by exact_mod_cast m.available
theorem size_one : (1:ℚ) ≤ m.size := by exact_mod_cast m.available

theorem step_pos : 0 < m.step := div_pos eps_pos (mul_pos (by norm_num) m.size_pos)

theorem step_small : m.step ≤ ε := by
  unfold step
  rw [div_le_iff₀ (mul_pos (by norm_num : (0:ℚ)<2) m.size_pos)]
  exact le_mul_of_one_le_right eps_pos.le (by linarith only [m.size_one])

theorem tol_eq : m.tol = 2*m.step*m.Y := by
  unfold tol step
  have := m.size_pos
  field_simp

theorem rounds_pos : 0 < m.rounds := Nat.mul_pos (by norm_num) m.available

theorem rounds_Q : 0 < (m.rounds:ℚ) := by exact_mod_cast m.rounds_pos

theorem duration : m.step*m.rounds*ε^2=1 := by
  unfold step rounds
  have := m.size_pos
  norm_num [ε]
  field_simp
  norm_num

def reaches (s : I → ℚ) (r : Trade I X) := ∑ i ∈ r.names, s i*m.y i

def Used (s : I → ℚ) (r : Trade I X) : Prop :=
  r.names ⊆ m.keys ∧ r.names.Nonempty ∧ 0 ≤ r.cost ∧
    (∀ i ∈ r.names, m.tol < s i*m.y i) ∧
    p*r.cost + m.tol ≤ m.reaches s r

def fee (s : I → ℚ) (i : I) : ℚ := if m.far i then (J-s i)*m.y i else 0
def farVolume (r : Trade I X) := ∑ i ∈ r.names, if m.far i then m.y i else 0

def Remote (r : Trade I X) : Prop :=
  m.farVolume r ≤ ε^2*p*r.cost

def tight (w : I → ℚ) := ∀ i ∈ m.keys, 0 ≤ w i ∧ w i ≤ m.y i

def share (w : I → ℚ) (r : Trade I X) := ∑ i ∈ r.names, w i

def ReplyBound (s v w : I → ℚ) (B : ℚ) : Prop :=
  (∀ i ∈ m.keys, 0 ≤ v i ∧ v i ≤ 1) ∧
  (∑ i ∈ m.keys, (s i*m.y i-J*w i)*v i) ≤
    B+ε*m.Y + ∑ i ∈ m.keys, m.fee s i

def node (m : Desk I) (s w : I → ℚ) (i : I) :=
  let t := J*w i/m.y i
  m.y i*(s i-t)^2+(2/ε)*m.fee s i
def pot (s w : I → ℚ) := ∑ i ∈ m.keys, m.node s w i

theorem boundary {w : I → ℚ} (hw : m.tight w) {i : I} (hi : i ∈ m.keys) :
    0 ≤ J*w i/m.y i ∧ J*w i/m.y i ≤ J :=
  ⟨div_nonneg (mul_nonneg Jpos.le (hw _ hi).1) (m.positive _ hi).le,
    (div_le_iff₀ (m.positive i hi)).mpr (mul_le_mul_of_nonneg_left (hw _ hi).2 Jpos.le)⟩

theorem nonneg {s : I → ℚ} (hs : pricesOK m s) (w : I → ℚ) : 0 ≤ m.pot s w := by
  apply sum_nonneg
  intro i hi
  have hy := (m.positive i hi).le
  have hf : 0 ≤ m.fee s i := by
    unfold fee
    split
    · exact mul_nonneg (sub_nonneg.mpr (hs _ hi).2) hy
    · exact le_rfl
  exact add_nonneg (mul_nonneg hy (sq_nonneg _))
    (mul_nonneg (div_nonneg (by norm_num) eps_pos.le) hf)

theorem start {w : I → ℚ} (hw : m.tight w) :
    m.pot (fun _ => 0) w ≤ (1+2/ε)*m.Y := by
  unfold pot Y
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨ht,ht'⟩ := m.boundary hw hi
  have hy := (m.positive i hi).le
  have hv : (J*w i/m.y i)^2 ≤ 1 := by
    have ha := ht'.trans Jone
    nlinarith only [ha,mul_nonneg ht (sub_nonneg.mpr ha)]
  have hf : m.fee (fun _ => 0) i ≤ m.y i := by
    unfold fee
    split
    · rw [sub_zero];exact mul_le_of_le_one_left hy Jone
    · exact hy
  simp only [node,zero_sub,neg_sq]
  linarith only [mul_le_mul_of_nonneg_left hv hy,
    mul_le_mul_of_nonneg_left hf (show 0 ≤ 2/ε by norm_num [ε])]

end Desk
end Relay

