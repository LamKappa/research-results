import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

/-!
Bit compatibility in a common physical coordinate system. S denotes the
old source positions after the shift and T denotes the new source positions.
-/
set_option autoImplicit false
namespace Word3.Orbit

variable {P : Type*} [Fintype P] [DecidableEq P]
open Finset

def crossing (S T : Finset P) : ℕ := (T \ S).card

omit [Fintype P] in
theorem missing_card {S T : Finset P} (h : S.card = T.card) :
    (S \ T).card = crossing S T := by
  have h1 := card_sdiff_add_card_inter S T
  have h2 := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at h2
  unfold crossing
  omega

theorem missing_subset_new_row (S T : Finset P) : S \ T ⊆ Tᶜ := by
  intro i hi
  exact mem_compl.mpr (mem_sdiff.mp hi).2

def Agree (S T : Finset P) (a : ↥(Sᶜ) → Bool) (b : ↥T → Bool) : Prop :=
  ∀ i : P, ∀ hi : i ∉ S, ∀ hj : i ∈ T, a ⟨i,mem_compl.mpr hi⟩ = b ⟨i,hj⟩

instance agreeDecidable (S T : Finset P) (a : ↥(Sᶜ) → Bool) (b : ↥T → Bool) :
    Decidable (Agree S T a b) := by unfold Agree; infer_instance

abbrev Pair (S T : Finset P) :=
  {ab : (↥(Sᶜ) → Bool) × (↥T → Bool) // Agree S T ab.1 ab.2}

def merge (S T : Finset P) (a : ↥(Sᶜ) → Bool) (b : ↥T → Bool)
    (u : ↥(S \ T) → Bool) (i : P) : Bool :=
  if hs : i ∉ S then a ⟨i,mem_compl.mpr hs⟩
  else if ht : i ∈ T then b ⟨i,ht⟩
  else u ⟨i,mem_sdiff.mpr ⟨not_not.mp hs,ht⟩⟩

def observe (S T : Finset P) (w : P → Bool) : Pair S T :=
  ⟨(fun i => w i.1,fun i => w i.1),by intro i hi hj; rfl⟩

theorem merge_left (S T : Finset P) (ab : Pair S T) (u : ↥(S \ T) → Bool)
    (i : ↥(Sᶜ)) : merge S T ab.val.1 ab.val.2 u i = ab.val.1 i := by
  simp only [merge, dite_eq_left (mem_compl.mp i.property)]

theorem merge_right (S T : Finset P) (ab : Pair S T) (u : ↥(S \ T) → Bool)
    (i : ↥T) : merge S T ab.val.1 ab.val.2 u i = ab.val.2 i := by
  by_cases h : i.1 ∉ S
  · rw [merge, dite_eq_left h]
    exact ab.property _ h i.property
  · rw [merge, dite_eq_right h, dite_eq_left i.property]

theorem merge_free (S T : Finset P) (a : ↥(Sᶜ) → Bool) (b : ↥T → Bool)
    (u : ↥(S \ T) → Bool) (i : ↥(S \ T)) : merge S T a b u i = u i := by
  obtain ⟨hs,ht⟩ := mem_sdiff.mp i.property
  rw [merge, dite_eq_right (not_not.mpr hs), dite_eq_right ht]

/-- Each compatible pair and each free string specify exactly one word. -/
def splitEquiv (S T : Finset P) :
    (P → Bool) ≃ Pair S T × (↥(S \ T) → Bool) where
  toFun w := (observe S T w, fun i => w i.1)
  invFun x := merge S T x.1.val.1 x.1.val.2 x.2
  left_inv w := by
    funext i
    simp [merge, observe]
  right_inv x := by
    rcases x with ⟨ab,u⟩
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (funext (merge_left S T ab u)) (funext (merge_right S T ab u))
    · exact funext (merge_free S T _ _ u)

theorem compatible_pair_count {S T : Finset P} (h : S.card = T.card) :
    Fintype.card (Pair S T) = 2 ^ (Fintype.card P - crossing S T) := by
  have hc := Fintype.card_congr (splitEquiv S T)
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
      Fintype.card_bool, missing_card h] at hc
  have hj : crossing S T ≤ Fintype.card P := card_le_univ _
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ crossing S T from Nat.pow_pos (by decide))
  rw [← pow_add,Nat.sub_add_cancel hj]
  exact hc.symm

theorem completion_count {S T : Finset P} (h : S.card = T.card) (ab : Pair S T) :
    Fintype.card {w : P → Bool // observe S T w = ab} = 2 ^ crossing S T := by
  classical
  let e : {w : P → Bool // observe S T w = ab} ≃ (↥(S \ T) → Bool) :=
    { toFun := fun w => (splitEquiv S T w.1).2
      invFun := fun u => ⟨(splitEquiv S T).symm (ab,u), by
        exact congrArg Prod.fst ((splitEquiv S T).apply_symm_apply (ab,u))⟩
      left_inv := fun w => Subtype.ext ((splitEquiv S T).injective (by
        rw [Equiv.apply_symm_apply]
        exact Prod.ext w.property.symm rfl))
      right_inv := fun u => congrArg Prod.snd ((splitEquiv S T).apply_symm_apply (ab,u)) }
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,missing_card h]

end Word3.Orbit
