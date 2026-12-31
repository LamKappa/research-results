import Word3.Fill
import Word3.Grouped
import Mathlib.Data.Finset.Card

/-! A bucket word is constructed by processing the primary positions
in descending order. The list below is solely a value specification.
Its order is the order of occurrence in the primary array. -/
set_option autoImplicit false
set_option maxHeartbeats 360000
namespace BOne.Pockets
open Finset
variable {n m j i a : ℕ} (address : Fin n → ℕ)

def group (i a : ℕ) := ((List.finRange n).drop i).filter fun x => address x == a

theorem nodup (i a : ℕ) : (group address i a).Nodup :=
  List.Nodup.filter _ (List.nodup_finRange n).drop

theorem zero (a : ℕ) : group address n a = [] := by
  rw [group,List.drop_eq_nil_of_le (by simp)]
  rfl

theorem next (i : Fin n) (a : ℕ) :
    group address i.val a = if address i = a then i :: group address (i.val+1) a
      else group address (i.val+1) a := by
  have h : i.val < (List.finRange n).length := by simp
  unfold group
  rw [List.drop_eq_getElem_cons h]
  simp [List.filter_cons]

theorem belongs (a : ℕ) (j : Fin n) :
    j ∈ group address 0 a ↔ address j = a := by simp [group]

theorem shorter (i a : ℕ) : (group address i a).length ≤ n :=
  (List.length_filter_le ..).trans (by simp)

theorem capacity (i a : ℕ) :
    (group address i a).length ≤ (univ.filter fun j => address j = a).card := by
  rw [←List.toFinset_card_of_nodup (nodup address i a)]
  apply card_le_card
  intro j hj
  obtain ⟨_,h⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
  exact mem_filter.mpr ⟨mem_univ _,beq_iff_eq.mp h⟩

variable {α : Type}

def encode (b : ℕ) (v : α → ℕ) (l : List α) :=
  l.foldr (fun x y => v x + b*y) 0

theorem cons (b : ℕ) (v : α → ℕ) (x : α) (l : List α) :
    encode b v (x::l) = v x + b*encode b v l := rfl

theorem fits {b : ℕ} {v : α → ℕ} (lt : ∀ j, v j < b) (l : List α) :
    encode b v l < b^l.length := by
  induction l with
  | nil => simp [encode]
  | cons x l ih =>
    rw [cons,List.length_cons,pow_succ']
    exact (Nat.add_lt_add_right (lt x) _).trans_le (by
      rw [Nat.add_comm,←Nat.mul_succ];exact Nat.mul_le_mul_left _ ih)

def digit (b z i : ℕ) := z / b^i % b

theorem at_index {b : ℕ} {v : α → ℕ} (lt : ∀ j, v j < b) (l : List α) (i : ℕ) :
    digit b (encode b v l) i = (l[i]?.map v).getD 0 := by
  induction l generalizing i with
  | nil => simp [digit,encode]
  | cons x l ih =>
    cases i with
    | zero =>
      simp [digit,cons,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lt x)]
    | succ i =>
      have h : (v x + b*encode b v l)/b = encode b v l := by
        rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt (lt x)),Nat.div_eq_of_lt (lt x),zero_add]
      rw [digit,cons,pow_succ',← Nat.div_div_eq_div_mul,h,List.getElem?_cons_succ]
      exact ih i

theorem range_sum (l : List α) (g : α → ℤ) (v : ℕ → ℤ)
    (e : ∀ i, v i = (l[i]?.map g).getD 0) {K : ℕ} (h : l.length ≤ K) :
    ∑ j ∈ range K, v j = (l.map g).sum := by
  induction l generalizing K v with
  | nil =>
    apply sum_eq_zero
    intro i _
    simp [e]
  | cons x l ih =>
    cases K with
    | zero => simp at h
    | succ K =>
      rw [sum_range_succ',e 0,List.map_cons,List.sum_cons,add_comm]
      have h' : l.length ≤ K := Nat.le_of_succ_le_succ h
      have et : ∀ i, v (i+1) = (l[i]?.map g).getD 0 := by intro i;rw [e,List.getElem?_cons_succ]
      rw [ih _ et h']
      rfl

end BOne.Pockets
