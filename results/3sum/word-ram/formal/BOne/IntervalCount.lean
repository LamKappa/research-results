import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Number the surviving indices by their binary prefixes.
Rank zero is local to each singleton bucket. The right sibling
begins at the count of its left sibling. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace BOne.Interval
open Finset
variable {n : ℕ} (P : Fin n → Prop) [DecidablePred P]

def node (k : ℕ) (i : Fin n) := i.val / 2^k
def population := univ.filter P
def group (k b : ℕ) := (population P).filter fun i => node k i = b
def mass (k b : ℕ) := (group P k b).card

theorem step (k : ℕ) (i : Fin n) : node (k+1) i = node k i / 2 := by
  rw [node,node,pow_succ,Nat.div_div_eq_div_mul]

theorem mass_le (k b : ℕ) : mass P k b ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem root {d : ℕ} (h : n ≤ 2^d) : mass P d 0 = (population P).card := by
  have e : group P d 0 = population P :=
    filter_true_of_mem fun i _ => Nat.div_eq_of_lt (i.isLt.trans_le h)
  exact congrArg card e

theorem fork (k b : ℕ) : mass P (k+1) b = mass P k (2*b) + mass P k (2*b+1) := by
  have e : group P (k+1) b = group P k (2*b) ∪ group P k (2*b+1) := by
    ext i
    by_cases h : i ∈ population P <;> simp [group,h,step]
    omega
  have a : Disjoint (group P k (2*b)) (group P k (2*b+1)) := by
    refine disjoint_left.mpr ?_
    intro i h₀ h₁
    have u := (mem_filter.mp h₀).2
    have v := (mem_filter.mp h₁).2
    omega
  rw [mass,e,card_union_of_disjoint a]
  rfl

def ordinal (i : Fin n) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let b := 2*node (k+1) i
    if node k i = b then ordinal i k else mass P k b + ordinal i k

theorem bounds (i : Fin n) (hi : P i) (k : ℕ) :
    ordinal P i k < mass P k (node k i) := by
  induction k with
  | zero =>
    rw [ordinal,mass,card_pos]
    exact ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩
  | succ k ih =>
    rw [ordinal,fork]
    split
    · rename_i h
      exact (h ▸ ih : ordinal P i k < mass P k (2*node (k+1) i)).trans_le (Nat.le_add_right ..)
    · rename_i h
      have eq : node k i = 2*node (k+1) i+1 := by have := step k i;omega
      exact Nat.add_lt_add_left (eq ▸ ih) _

theorem pick_left (i : Fin n) (hi : P i) (k : ℕ) :
    ordinal P i (k+1) < mass P k (2*node (k+1) i) ↔ node k i = 2*node (k+1) i := by
  rw [ordinal]
  split
  · rename_i h
    exact iff_of_true (h ▸ bounds P i hi k) h
  · rename_i h
    exact iff_of_false (Nat.not_lt.mpr (Nat.le_add_right ..)) h

end BOne.Interval
