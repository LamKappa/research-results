import Word3.KronCode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
Mathematical and memory conventions for the integer transform. Index position
zero is the least significant digit. C has output rows and rank columns. A and B
have rank rows and source columns. An axis of length R is a padded integer axis.
-/

namespace Word3.Kron

open Word3.Ram

abbrev Index (R d : ℕ) := Fin d → Fin R
abbrev Vec (R d : ℕ) := Index R d → ℤ

variable {R d : ℕ}

def offset (i : Index R d) := ∑ k, (i k).val * R^k.val

def coeff (M : Mat R) (i j : Index R d) : ℤ := ∏ k, M (i k) (j k)

def action (M : Mat R) (x : Vec R d) : Vec R d := fun i => ∑ j, coeff M i j * x j

def entry (A B C : Mat R) (k i j : Fin R) : ℤ :=
  ∑ t, C k t * A t i * B t j

def contract (A B C : Mat R) (x y : Vec R d) : Vec R d :=
  fun k => ∑ i, ∑ j, (∏ l, entry A B C (k l) (i l) (j l)) * (x i * y j)

def tensor (A B C : Mat R) (x y : Vec R d) : Vec R d :=
  action C (fun i => action A x i * action B y i)

def Placed (m : Store) (addr : ℕ) (x : Vec R d) : Prop :=
  ∀ i, m (addr + offset i) = x i

def Bounded (x : Vec R d) (V : ℕ) : Prop := ∀ i, (x i).natAbs ≤ V

def CoeffBound (M : Mat R) (H : ℕ) : Prop :=
  1 ≤ H ∧ ∀ i j, (M i j).natAbs ≤ H

def growth (R H d : ℕ) := (R*H)^d

def Outside (i addr n : ℕ) : Prop := i < addr ∨ addr+n ≤ i

def Separate (a b n : ℕ) : Prop := a+n ≤ b ∨ b+n ≤ a

def Segment (s a n : ℕ) : Prop := 16 ≤ a ∧ a+n ≤ s

structure Layout (s a b c n : ℕ) : Prop where
  left : Segment s a n
  right : Segment s b n
  temp : Segment s c n
  lr : Separate a b n
  lt : Separate a c n
  rt : Separate b c n

def Preserves (m n : Store) (a b c len : ℕ) : Prop :=
  ∀ i, (i < 4 ∨ 16 ≤ i) → Outside i a len → Outside i b len → Outside i c len → n i = m i

def Controls (m : Store) (d a b c : ℕ) : Prop :=
  m 0 = (d : ℤ) ∧ m 1 = (a : ℤ) ∧ m 2 = (b : ℤ) ∧ m 3 = (c : ℤ)

end Word3.Kron
