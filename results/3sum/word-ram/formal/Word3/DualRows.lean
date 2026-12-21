import Word3.StreamFeed
import Word3.OneOffer

/-! A pair of records for each pair of input positions is unnecessary.
The record tape has exactly one slot per source position. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Panel
open Stream.Rates Finset

structure Dual (a b : ℕ) (A B : Type) where
  left : Fin a → A
  right : Fin b → B
  f : Fin a → ℤ
  g : Fin b → ℤ

namespace Dual
variable {l r p m k v e : ℕ} {A B X : Type}

def rows (u : Dual l r A B) : Fin (l+r) → A ⊕ B :=
  Fin.append (fun z => .inl (u.left z)) (fun z => .inr (u.right z))

theorem left_row (u : Dual l r A B) (i : Fin l) :
    u.rows (Fin.castAdd r i) = .inl (u.left i) := by rw [rows,Fin.append_left]

theorem right_row (u : Dual l r A B) (i : Fin r) :
    u.rows (Fin.natAdd l i) = .inr (u.right i) := by rw [rows,Fin.append_right]

def amount (u : Dual l r A B) := Fin.append u.f u.g
def weight (u : Dual l r A B) := Instance.pad u.amount

theorem first (u : Dual l r A B) (i : Fin l) : u.weight (Fin.castAdd r i).val = u.f i := by
  rw [weight,Source.pad_hit,amount,Fin.append_left]

theorem second (u : Dual l r A B) (i : Fin r) : u.weight (Fin.natAdd l i).val = u.g i := by
  rw [weight,Source.pad_hit,amount,Fin.append_right]

theorem bound {W : ℕ} (u : Dual l r A B)
    (hl : ∀ i, (u.f i).natAbs ≤ W) (hr : ∀ i, (u.g i).natAbs ≤ W) :
    ∀ i < l+r, (u.weight i).natAbs ≤ W := by
  intro i hi
  suffices ∀ t : Fin (l+r), (u.weight t.val).natAbs ≤ W from this ⟨i,hi⟩
  intro t
  cases t using Fin.addCases with
  | left j => rw [first];exact hl j
  | right j => rw [second];exact hr j

variable [DecidableEq X]
variable (u : Dual l r (LeftKey p m k v e) (UnshiftedKey p m k v e X))

theorem left_at (h a d s) :
    leftOf u.rows u.weight h a d s =
    ∑ i, if u.left i = (h,a,d,s) then u.f i else 0 := by
  rw [leftOf,Fin.sum_univ_add]
  simp only [left_row,right_row,Sum.inl.injEq,first,
    reduceCtorEq,↓reduceIte,sum_const_zero,add_zero]

theorem right_at (b t d s) :
    rightOf u.rows u.weight b t d s =
    ∑ i, if u.right i = (b,t,d,s) then u.g i else 0 := by
  rw [rightOf,Fin.sum_univ_add]
  simp only [left_row,right_row,Sum.inr.injEq,second,
    reduceCtorEq,↓reduceIte,sum_const_zero,zero_add]

end Dual

variable {l : ℕ} {A : Type} [DecidableEq A]

def signal (v : Fin l → ℤ) (S : Finset ℤ) (f : ℤ → ℤ) (i : Fin l) :=
  if Source.position v (v i) = (i.val:ℤ)+1 ∧ v i ∈ S then f (v i) else 0

theorem signal_sum (v : Fin l → ℤ) {S : Finset ℤ} (h : S ⊆ Grouped.keys v)
    (F : ℤ → A) (w : ℤ → ℤ) (k : A) :
    (∑ i, if F (v i) = k then signal v S w i else 0) =
    ∑ a ∈ S, if F a = k then w a else 0 := by
  rw [← primary_sum v h (fun a => if F a = k then w a else 0)]
  apply sum_congr rfl
  intro i _
  by_cases e : F (v i) = k <;> simp [signal,e]

end Word3.Panel
