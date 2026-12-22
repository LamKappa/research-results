import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Counting the images of sets under uniform permutations, using natural numbers throughout. -/
namespace Exchange
open Finset Fintype
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def images (s t : Finset X) : Finset (Equiv.Perm X) :=
  univ.filter fun f => s.image f = t

def into (s t : Finset X) : Finset (Equiv.Perm X) :=
  univ.filter fun f => ∀ a ∈ s, f a ∈ t

theorem images_size (s t : Finset X) (hc : t.card = s.card) :
    (images s t).card = (images s s).card := by
  let e := Fintype.equivOfCardEq (α := ↥t) (β := ↥s) (by simpa using hc)
  let u := Equiv.extendSubtype (p := fun i => i ∈ t) (q := fun i => i ∈ s) e
  have he : t.image u = s := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact e.extendSubtype_mem i hi
    · rw [card_image_of_injective _ u.injective, hc]
  apply Finset.card_equiv ((Equiv.refl X).equivCongr u)
  intro f
  have hx : ((Equiv.refl X).equivCongr u) f = f.trans u := by rfl
  simp only [images,mem_filter,mem_univ,true_and,hx]
  have hh : s.image (f.trans u) = (s.image f).image u := by rw [image_image]; rfl
  rw [hh]
  constructor
  · intro h
    rw [h,he]
  · intro h
    exact image_injective u.injective (h.trans he.symm)

theorem count_into (s t : Finset X) :
    (into s t).card = t.card.choose s.card * (images s s).card := by
  let g := fun f : Equiv.Perm X => s.image f
  have maps : (↑(into s t) : Set (Equiv.Perm X)).MapsTo g (t.powersetCard s.card) := by
    intro f hf
    apply mem_powersetCard.mpr
    refine ⟨?_,card_image_of_injective _ f.injective⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hf).2 i hi
  have fiber (v : Finset X) (hv : v ∈ t.powersetCard s.card) :
      ((into s t).filter fun f => g f = v).card = (images s s).card := by
    rw [← images_size s v (mem_powersetCard.mp hv).2]
    congr 1
    ext f
    simp only [into,images,g,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    intro h i hi
    apply (mem_powersetCard.mp hv).1
    rw [← h]
    exact mem_image_of_mem _ hi
  rw [card_eq_sum_card_fiberwise maps, sum_congr rfl fiber, sum_const, card_powersetCard, nsmul_eq_mul, Nat.cast_id]

theorem total_perms (s : Finset X) :
    Fintype.card (Equiv.Perm X) =
      (Fintype.card X).choose s.card * (images s s).card := by
  simpa [into] using count_into s univ

theorem into_le (s t : Finset X) {b w : ℕ} (hn : Fintype.card X = b)
    (hs : 2*s.card ≤ b) (ht : t.card ≤ w) :
    (into s t).card * b ^ s.card ≤ Fintype.card (Equiv.Perm X) * (2*w) ^ s.card := by
  have le : (t.card.choose s.card) * b ^ s.card ≤ b.choose s.card * (2*w) ^ s.card := by
    apply Nat.le_of_mul_le_mul_left _ s.card.factorial_pos
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ ≤ w^s.card * (2 * (b + 1 - s.card)) ^ s.card :=
        Nat.mul_le_mul ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left ht _))
          (Nat.pow_le_pow_left (by omega) _)
      _ = (b + 1 - s.card)^s.card * (2*w)^s.card := by rw [← mul_pow,← mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_sub_le_descFactorial _ _)
  rw [count_into,total_perms s,hn]
  exact (Nat.mul_right_comm ..).trans_le
    ((Nat.mul_le_mul_right _ le).trans_eq (Nat.mul_right_comm ..))

theorem subsets_le (n k : ℕ) : n.choose k * k^k ≤ (4*n)^k := by
  have hc := calc
    k^k ≤ (2*k+1-k)^k := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2*k).descFactorial k := Nat.pow_sub_le_descFactorial _ _
    _ = k.factorial * (2*k).choose k := Nat.descFactorial_eq_factorial_mul_choose ..
    _ ≤ k.factorial * 4^k := Nat.mul_le_mul_left _ ((Nat.choose_le_two_pow ..).trans_eq
      (by rw [pow_mul];rfl))
  calc
    _ ≤ n.choose k * (k.factorial * 4^k) := Nat.mul_le_mul_left _ hc
    _ = 4^k * (k.factorial*n.choose k) := by ring
    _ ≤ (4*n)^k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow ..)

end
end Exchange
