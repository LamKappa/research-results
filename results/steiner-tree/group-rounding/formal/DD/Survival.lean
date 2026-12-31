import DD.Balance
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Finite clock law on sets of unmarked leaves. The definition uses the
containment basis. The insertion theorem identifies the actual independent
subset clocks. The resulting leaf states need not be independent. -/
namespace DD.Clock
open Finset
variable {V I : Type} [DecidableEq V]
noncomputable section
def decay (a t : ℝ) := Real.exp (-(a*t))

theorem decay_pos (a t : ℝ) : 0 < decay a t := Real.exp_pos _
theorem decay_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : decay a t ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha ht))

@[simp] theorem decay_zero (t : ℝ) : decay 0 t = 1 := by simp [decay]
@[simp] theorem decay_start (a : ℝ) : decay a 0 = 1 := by simp [decay]

theorem decay_add (a b t : ℝ) : decay (a+b) t = decay a t * decay b t := by
  unfold decay; rw [add_mul,neg_add,Real.exp_add]

def avg (J : Finset I) (G : I → Finset V) (x : I → ℝ) (t : ℝ)
    (A : Finset V) (f : Finset V → ℝ) : ℝ :=
  ∑ B ∈ A.powerset, coeff f B * decay (mu J G x B) t

variable {J : Finset I} {G : I → Finset V} {x : I → ℝ} {t : ℝ}
    {A : Finset V} {f g : Finset V → ℝ}

@[simp] theorem avg_empty :
    avg (∅ : Finset I) G x t A f = f A := by
  simp [avg, mu,recover]

@[simp] theorem avg_start : avg J G x 0 A f = f A := by simp [avg,recover]

theorem avg_insert [DecidableEq I] {i : I} (hi : i ∉ J) :
    avg (insert i J) G x t A f =
    decay (x i) t * avg J G x t A f +
    (1 - decay (x i) t) * avg J G x t (A \ G i) f := by
  have eq : (A \ G i).powerset = A.powerset.filter (fun B => Disjoint B (G i)) := by
    ext B
    rw [mem_powerset,mem_filter,mem_powerset,Finset.disjoint_left]
    constructor
    · intro h
      exact ⟨fun a ha => (mem_sdiff.mp (h ha)).1,fun _ ha => (mem_sdiff.mp (h ha)).2⟩
    · rintro ⟨s,d⟩ a ha
      exact mem_sdiff.mpr ⟨s ha,d ha⟩
  unfold avg
  rw [eq,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  have e : mu (insert i J) G x B = (if Disjoint B (G i) then 0 else x i) + mu J G x B := by
    unfold mu; rw [sum_insert hi]
  rw [e,decay_add]
  split
  · rw [decay_zero]; ring
  · ring

theorem avg_const (c : ℝ) : avg J G x t A (fun _ => c) = c := by
  classical
  induction J using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i J hi ih =>
    rw [avg_insert hi,ih,ih]
    ring

theorem avg_add : avg J G x t A (fun B => f B + g B) =
    avg J G x t A f + avg J G x t A g := by
  simp only [avg, coeff,mul_add, Finset.sum_add_distrib, add_mul]

theorem avg_scale (c : ℝ) :
    avg J G x t A (fun B => c * f B) = c * avg J G x t A f := by
  simp only [avg,coeff, Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem avg_mono (hx : ∀ i ∈ J, 0 ≤ x i) (ht : 0 ≤ t)
    (h : ∀ B ⊆ A, f B ≤ g B) : avg J G x t A f ≤ avg J G x t A g := by
  classical
  induction J using Finset.induction_on generalizing A with
  | empty => simpa using h A (Subset.refl A)
  | @insert i J hi ih =>
    have a : ∀ j ∈ J, 0 ≤ x j := fun j hj => hx j (mem_insert_of_mem hj)
    rw [avg_insert hi,avg_insert hi]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih a h) (decay_pos ..).le)
      (mul_le_mul_of_nonneg_left (ih a (fun B sub => h B (sub.trans sdiff_subset)))
        (sub_nonneg.mpr (decay_le (hx i (mem_insert_self ..)) ht)))

def unmarked (B S : Finset V) : ℝ := if B ⊆ S then 1 else 0

theorem survival (B : Finset V) :
    avg J G x t A (unmarked B) = if B ⊆ A then decay (mu J G x B) t else 0 := by
  classical
  induction J using Finset.induction_on generalizing A with
  | empty => simp [unmarked,mu]
  | @insert i J hi ih =>
    rw [avg_insert hi,ih,ih]
    have e : B ⊆ A \ G i ↔ B ⊆ A ∧ Disjoint B (G i) := by
      rw [Finset.disjoint_left]
      constructor
      · intro h
        exact ⟨fun a ha => (mem_sdiff.mp (h ha)).1,fun _ ha => (mem_sdiff.mp (h ha)).2⟩
      · rintro ⟨s,d⟩ a ha
        exact mem_sdiff.mpr ⟨s ha,d ha⟩
    simp only [e,mu,sum_insert hi,decay_add]
    by_cases hs : B ⊆ A
    · by_cases hd : Disjoint B (G i) <;> simp [hs,hd] ; ring
    · simp [hs]
end
end DD.Clock
