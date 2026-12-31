import BOne.Capacity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Explicit binary generation of the field digits, and the tag budget.
All choices here are for the fixed local table, not for an input list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne.Binary
open Layout Finset

theorem generate {n k : ℕ} (h : n < 2^k) :
    ∃ w : Fin k → Bool, ∑ i : Fin k, (if w i then (2:ℕ)^i.val else 0) = n := by
  induction k generalizing n with
  | zero =>
    have hz : n = 0 := by simp at h;omega
    exact ⟨fun _ => false,by simp [hz]⟩
  | succ k ih =>
    rw [pow_succ] at h
    by_cases hn : 2^k ≤ n
    · obtain ⟨w,hw⟩ := ih (n:=n-2^k) (by omega)
      refine ⟨Fin.snoc w true,?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc,Fin.val_castSucc,Fin.snoc_last,Fin.val_last,ite_true,hw]
      omega
    · obtain ⟨w,hw⟩ := ih (lt_of_not_ge hn)
      refine ⟨Fin.snoc w false,?_⟩
      rw [Fin.sum_univ_castSucc]
      simp [hw]

variable {p k : ℕ} [NeZero p]

theorem digit (h : p ≤ 2^k) (x : ZMod p) :
    ∃ w : Fin k → Bool, ∑ i : Fin k, (if w i then (2:ZMod p)^i.val else 0) = x := by
  obtain ⟨w,hw⟩ := generate (x.val_lt.trans_le h)
  refine ⟨w,?_⟩
  have h' := congrArg (fun z : ℕ => (z : ZMod p)) hw
  simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero,
    ZMod.natCast_zmod_val] using h'

def digits (p : ℕ) (A : Type) [DecidableEq A] (k : ℕ) (u : A × Fin k) (a : A) :
    ZMod p := if u.1 = a then 2^u.2.val else 0

theorem generate_all (A : Type) [DecidableEq A] [Fintype A] (h : p ≤ 2^k) :
    Function.Surjective (value (digits p A k)) := by
  intro x
  choose w hw using fun a => digit h (x a)
  refine ⟨fun y => w y.1 y.2,?_⟩
  funext a
  unfold value
  rw [Fintype.sum_prod_type,sum_apply,Fintype.sum_eq_single a]
  · rw [sum_apply]
    simpa [digits,ite_apply] using hw a
  · intro b hba
    simp [sum_apply,digits,ite_apply,hba]

variable {A B T H E U : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype T] [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]

def payload (h : p ≤ 2^k)
    (base : T → Ax H E U) (row : (A → ZMod p) →+ Ax H E U)
    (source : (B → ZMod p) →+ H)
    (hs : Function.Surjective source)
    (hr : ∀ r, ∃ t a, row a + base t = r) :
    Payload T (A × Fin k) (B × Fin k) H E U where
  base := base
  first a := row (digits p A k a)
  second b := source (digits p B k b)
  rows r := by
    obtain ⟨t,v,hv⟩ := hr r
    obtain ⟨w,hw⟩ := generate_all A h v
    refine ⟨t,w,?_⟩
    rw [← hv,← hw]
    simp [value,map_sum,apply_ite row]
  sources r := by
    obtain ⟨v,hv⟩ := hs r
    obtain ⟨w,hw⟩ := generate_all B h v
    refine ⟨w,?_⟩
    rw [← hv,← hw]
    simp [value,map_sum,apply_ite source]

theorem cover_tag {B : Type} [Fintype B] [Nonempty B] (h : Fintype.card B ≤ Fintype.card T) :
    ∃ f : T → B, Function.Surjective f := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨Function.invFun f,(Function.leftInverse_invFun f.injective).surjective⟩

end BOne.Binary
