import RP.Ticket.Budget
namespace Tickets
open Finset
variable {I : Type} [DecidableEq I] {A : Finset I} {F : Fam I}
    {w f : I → ℚ} {B : I → Book I} {i : I}

def total (A : Finset I) (f : I → ℚ) (B : I → Book I) (w : I → ℚ) :=
  ∑ i ∈ A,f i*(w i + potential (B i) w)

def lawful (A : Finset I) (F : Fam I) (B : I → Book I) :=
  ∀ i ∈ A, ∀ z ∈ B i, valid F z

theorem total_linear (w : I → ℚ) (hl : lawful A F B) (i : I) (f : I → ℚ) :
    w i*total A f B (toggle w i 1)+(1-w i)*total A f B (toggle w i 0) = total A f B w := by
  unfold total
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have ha : w i*toggle w i 1 j+(1-w i)*toggle w i 0 j=w j := by
    by_cases e : j=i
    · subst j;simp [toggle]
    simp only [toggle,ite_eq_right e]
    ring
  have hp := pot_linear w (hl j hj) i
  linear_combination (f j) * ha + (f j) * hp

def choose (T : (I → ℚ) → ℚ) (w : I → ℚ) (i : I) :=
  if T (toggle w i 1) ≤ T (toggle w i 0) then toggle w i 1 else toggle w i 0

theorem total_decreases (hw : unitRange w) (hl : lawful A F B) (i : I) (f : I → ℚ) :
    total A f B (choose (total A f B) w i) ≤ total A f B w := by
  have h := total_linear w hl i f
  unfold choose
  split
  next he => linarith only [h,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (hw i).2)]
  next he => linarith only [h,mul_le_mul_of_nonneg_left (le_of_not_ge he) (hw i).1]

theorem choose_range (T : (I → ℚ) → ℚ) (i : I) (h : unitRange w) :
    unitRange (choose T w i) := by
  unfold choose; split
  · exact toggle_range h zero_le_one le_rfl _
  exact toggle_range h le_rfl zero_le_one _

def finish (T : (I → ℚ) → ℚ) : List I → (I → ℚ) → (I → ℚ)
 | [],w => w
 | j::js,w => choose T (finish T js w) j

theorem finish_built (T : (I → ℚ) → ℚ) (l : List I) (h : unitRange w) :
    unitRange (finish T l w) ∧
    ∀ i ∈ l, finish T l w i = 0 ∨ finish T l w i = 1 := by
  induction l with
  | nil => exact ⟨h,by simp⟩
  | cons j l ih =>
    rw [finish]
    refine ⟨choose_range T j ih.1,?_⟩
    intro i hi
    by_cases hh : i=j
    · subst i
      unfold choose
      split <;> simp [toggle]
    have hc := ih.2 i ((List.mem_cons.mp hi).resolve_left hh)
    unfold choose
    split <;> simp only [toggle,ite_eq_right hh] <;> exact hc

theorem finish_price (hw : unitRange w) (hl : lawful A F B) (l : List I) (f : I → ℚ) :
    total A f B (finish (total A f B) l w) ≤ total A f B w := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [finish]
    exact (total_decreases (finish_built _ l hw).1 hl i _).trans ih

def live (A : Finset I) (B : I → Book I) (w : I → ℚ) :=
  A.filter fun i => w i=0 ∧ safe (B i) w

theorem lost_le (hw : unitRange w) (h : ∀ i ∈ A, w i = 0 ∨ w i=1) (hf : ∀ i ∈ A, 0 ≤ f i)
    (B : I → Book I) :
    (∑ i ∈ A \ live A B w,f i) ≤ total A f B w := by
  unfold total
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show A \ live A B w ⊆ A from sdiff_subset)
    (fun j hj _ => mul_nonneg (hf j hj) (add_nonneg (hw j).1 (nn_potential hw _))))
  apply sum_le_sum
  intro i hi
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
  have h₁ : 1 ≤ w i + potential (B i) w := by
    rcases h _ ha with hz|ho
    · rw [hz,zero_add]
      exact safe_budget hw (fun hs => hb (mem_filter.mpr ⟨ha,hz,hs⟩))
    rw [ho]
    exact le_add_of_nonneg_right (nn_potential hw _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ (hf _ ha)
end Tickets
