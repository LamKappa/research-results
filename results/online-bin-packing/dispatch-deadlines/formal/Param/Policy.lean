import Param.Statement
import OBP.FF
import OBP.Seed

/-! Complete a promised policy with FF steps after a violation.
On promised inputs the entire list of bins agrees. -/
noncomputable section
namespace OBP.Param
variable {η : ℝ}

theorem Input.tail {x : Item} {xs : List Item} (h : Input η (x :: xs)) : Input η xs :=
  ⟨h.1.1, fun y hy => h.2 y (List.mem_cons_of_mem x hy)⟩

def restrict (A : Online) (η : ℝ) : Policy η :=
  ⟨A.run, A.nil, fun x xs h => A.step x xs h.1⟩

theorem restrict_first (η : ℝ) : (restrict firstFit η).First :=
  fun x xs h => firstFit_isFF x xs h.1

namespace Policy
variable (A : Policy η)

open Classical in
def complete : List Item → List Bin
  | [] => []
  | x :: xs => if Input η (x :: xs) then A.run (x :: xs)
    else Classical.choose (FF.next_exists x (complete xs))

theorem agree {xs} (h : Input η xs) : A.complete xs = A.run xs := by
  classical
  cases xs with
  | nil => exact A.nil.symm
  | cons => rw [complete, ite_eq_left h]

def total : Online where
  run := A.complete
  nil := rfl
  step x xs _ := by
    classical
    by_cases h : Input η (x :: xs)
    · rw [A.agree h,A.agree h.tail]
      exact A.step x xs h
    rw [complete,ite_eq_right h]
    exact FF.legal (Classical.choose_spec (FF.next_exists x (A.complete xs)))

theorem total_first (hA : A.First) : IsFF A.total := by
  intro x xs _
  classical
  change FirstStep x (A.complete xs) (A.complete (x::xs))
  by_cases h : Input η (x :: xs)
  · rw [A.agree h,A.agree h.tail]
    exact hA x xs h
  rw [complete,ite_eq_right h]
  exact Classical.choose_spec (FF.next_exists x (A.complete xs))

theorem total_cost {xs} (h : Input η xs) : cost A.total xs = A.count xs :=
  congrArg List.length (A.agree h)

theorem packing {xs} (h : Input η xs) : Pack (A.count xs) (xs : Bin) := by
  rw [← A.total_cost h]
  exact A.total.packing h.1

end Policy

theorem band_floor (hη : 0 < η) (h : η ≤ 1/3) : Band ⌊1 / η⌋₊ η := by
  have hl : 3 ≤ ⌊1/η⌋₊ :=
    Nat.le_floor (by rw [le_div_iff₀ hη]; norm_num; linarith)
  have hk : 0 < (⌊1/η⌋₊:ℝ) := by exact_mod_cast (show 0 < ⌊1/η⌋₊ by omega)
  exact ⟨hl,(one_div_lt (by positivity) hη).mpr (Nat.lt_floor_add_one _),
    (le_div_iff₀ hk).mpr (by linarith [(le_div_iff₀ hη).mp (Nat.floor_le
      (show 0 ≤ 1 / η by positivity))])⟩

theorem Band.index {r} (h : Band r η) : ⌊1 / η⌋₊ = r := by
  have hr : (3:ℝ) ≤ r := by exact_mod_cast h.1
  have hp : 0 < η := lt_trans (by positivity) h.2.1
  exact (Nat.floor_eq_iff (by positivity : 0 ≤ 1/η)).mpr
    ⟨(le_div_iff₀ hp).mpr (by linarith [(le_div_iff₀ (by linarith : (0:ℝ)<r)).mp h.2.2]),
      (one_div_lt (by positivity) hp).mp h.2.1⟩

theorem Band.small {r} (h : Band r η) : η ≤ 1/3 :=
  h.2.2.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h.1))

theorem curve_unique (hp : 0 < η) : ∃! R, Curve η R := by
  by_cases h : 1/3 < η
  · refine ⟨16/7,.inl ⟨h,rfl⟩,?_⟩
    rintro _ (⟨_,rfl⟩|⟨r,hr,_⟩)
    · rfl
    · exact (h.not_ge hr.small).elim
  refine ⟨ratio ⌊1/η⌋₊,.inr ⟨_,band_floor hp (le_of_not_gt h),rfl⟩,?_⟩
  rintro _ (⟨hh,_⟩|⟨r,hr,rfl⟩)
  · contradiction
  · rw [hr.index]

theorem curve_formula (hp : 0 < η) : Curve η (ratio (max 2 ⌊1/η⌋₊)) := by
  by_cases h : 1/3 < η
  · have hi : ⌊1/η⌋₊ < 3 := by
      have h1 := Nat.floor_le (show 0 ≤ 1/η by positivity)
      exact_mod_cast h1.trans_lt ((one_div_lt (by norm_num) hp).mp h)
    rw [max_eq_left (by omega)]
    exact .inl ⟨h,by norm_num [ratio]⟩
  · have b := band_floor hp (le_of_not_gt h)
    rw [max_eq_right (by have := b.1; omega)]
    exact .inr ⟨_,b,rfl⟩

end OBP.Param
