import BOne.RowStep
import BOne.RepeatRun
import Mathlib.Data.Int.NatAbs

/-! Stream whole vectors into one sum without storing the table
of all vectors. Every operand may depend on the chosen row. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace BOne.Arrays
open Word3 Word3.Ram Finset
variable {X : Type} {C : Context X} {N M S T : X → ℕ}
  {f : (x : X) → Fin (N x) → Fin (M x) → ℤ}

def Modest (C : Context X) {N M : X → ℕ} (f : (x : X) → Fin (N x) → Fin (M x) → ℤ) :=
  ∃ d, ∀ x i j, (f x i j).natAbs ≤ (C.n x+2)^d

def later {N M : X → ℕ} (f : (x : X) → Fin (N x) → Fin (M x) → ℤ)
    (x : X) (k : ℕ) (j : Fin (M x)) :=
  ∑ i, if k ≤ i.val then f x i j else 0

def total {N M : X → ℕ} (f : (x : X) → Fin (N x) → Fin (M x) → ℤ)
    (x : X) (j : Fin (M x)) := ∑ i, f x i j

theorem later_zero (f : (x : X) → Fin (N x) → Fin (M x) → ℤ)
    (x : X) (j : Fin (M x)) : later f x (N x) j = 0 :=
  sum_eq_zero fun i _ => ite_eq_right (Nat.not_le.mpr i.isLt)

theorem later_add (f : (x : X) → Fin (N x) → Fin (M x) → ℤ)
    (x : X) (i : Fin (N x)) (j : Fin (M x)) :
    later f x i.val j = f x i j + later f x (i.val+1) j := by
  have e : ∀ z : Fin (N x), (if i.val ≤ z.val then f x z j else 0) =
      (if z = i then f x i j else 0) + (if i.val+1 ≤ z.val then f x z j else 0) := by
    intro z
    by_cases h : z = i
    · subst z;simp
    · rw [ite_eq_right h,zero_add]
      have v : z.val ≠ i.val := fun t => h (Fin.ext t)
      split_ifs <;> first | rfl | omega
  unfold later
  simp_rw [e]
  rw [sum_add_distrib]
  simp

theorem Modest.safe (h : Modest C f) (hn : NatFast C N) : Iter.Safe C N (later f) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := hn.word
  refine ⟨b+a,fun x i _ j => ?_⟩
  unfold later
  apply (Int.natAbs_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ ((C.n x+2)^a) (by
    intro y _
    split
    · exact ha _ _ _
    · simp)).trans
  rw [smul_eq_mul,card_univ,Fintype.card_fin,pow_add]
  exact Nat.mul_le_mul_right _ (hb _)

theorem Modest.sum (h : Modest C f) (hn : NatFast C N) : Small C (total f) := by
  obtain ⟨d,k⟩ := h.safe hn
  exact ⟨d,fun x j => by simpa [total,later] using k x 0 (Nat.zero_le _) j⟩

theorem Modest.flat (h : Modest C f) : Small C (flatten f) := by
  obtain ⟨d,k⟩ := h
  exact ⟨d,fun _ _ => k _ _ _⟩

end BOne.Arrays
