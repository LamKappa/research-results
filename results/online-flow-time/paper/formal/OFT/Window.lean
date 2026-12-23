module

public import OFT.Layout
public import OFT.Duo
public import OFT.Packing

/-! One window for each selected old job, then the unit train, then
one large enough window for each deferred job. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Finset Role
open scoped Classical

variable {q M : ℕ}

def reserve (i : Fin q) : ℝ := 621 * power i

theorem reserve_nat (i : Fin q) : NatTime (reserve i) :=
  (show NatTime 621 from ⟨621,by norm_num⟩).mul (power_int _)
theorem reserve_nn (i : Fin q) : 0 ≤ reserve i := (reserve_nat _).nn

namespace Layout
variable (L : Layout q) {i k : Fin q} {j y : Role}

def deferred (i : Fin q) := (L.rounds i).pack.late
def later (M : ℕ) (i : Fin q) := L.T+M + prior univ reserve i

def whenOld (M : ℕ) (i : Fin q) (j : Role) :=
  if j ∈ L.deferred i then L.later M i else (L.zoom i).time ((L.rounds i).pack.st j)

def whenRun (M : ℕ) : Jobs q M → ℝ :=
  Sum.elim (fun z => L.whenOld M z.1 z.2) L.trainTime

theorem when_nat (j : Jobs q M) : NatTime (L.whenRun M j) := by
  rcases j with ⟨i,x⟩|j
  · change NatTime (L.whenOld M i x)
    unfold whenOld;split
    · exact (L.total_nat.add (NatTime.nat M)).add (prior_nat reserve_nat i)
    · exact (L.zoom i).natural ((L.rounds i).pack.time_nat _)
  · exact L.total_nat.add (prior_nat (fun _ => NatTime.one) _)

theorem later_ge (M : ℕ) (i : Fin q) : L.T+M ≤ L.later M i :=
  le_add_of_nonneg_right (prior_nn reserve_nn _)
theorem later_le (M : ℕ) (i : Fin q) :
    L.later M i + reserve i ≤ L.T + M + 621*scaleSum q := by
  rw [later,add_assoc]
  apply add_le_add le_rfl
  change _ ≤ 621 * ∑ k : Fin q, power k
  rw [mul_sum]
  exact prior_le reserve_nn (mem_univ _)

theorem job_cap (i : Fin q) (j : Role) : (L.job i j).p ≤ reserve i := by
  have h : (L.rounds i).amount j ≤ 621 := (single_le_sum
    (f:=(L.rounds i).amount) (fun k _ => ((L.rounds i).pos k).le) (mem_univ j)).trans (L.rounds i).cap
  rw [job_p,reserve,mul_comm]
  exact mul_le_mul_of_nonneg_right h (power_pos _).le

theorem early_fits (M : ℕ) (h : j ∉ L.deferred i) :
    (L.job i j).r ≤ L.whenOld M i j ∧ L.whenOld M i j + (L.job i j).p ≤ L.cutoff i := by
  obtain ⟨hr,hc⟩ := (L.rounds i).pack.fits j h
  rw [whenOld,ite_eq_right h,job_r,job_p]
  refine ⟨(L.zoom i).mono hr,?_⟩
  change L.beginAt i + power i * _ + _ ≤ L.beginAt i + power i * (L.rounds i).dur
  rw [add_assoc,←mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (power_pos _).le)

theorem old_start (M : ℕ) (i : Fin q) (j : Role) : (L.job i j).r ≤ L.whenOld M i j := by
  by_cases h : j ∈ L.deferred i
  · rw [whenOld,ite_eq_left h]
    exact (L.job_release i j).2.le.trans ((L.cut_le i).trans
      ((le_add_of_nonneg_right (Nat.cast_nonneg M)).trans (L.later_ge M i)))
  · exact (L.early_fits M h).1

theorem early_le (M : ℕ) (h : j ∉ L.deferred i) : L.whenOld M i j + (L.job i j).p ≤ L.T :=
  (L.early_fits M h).2.trans (L.cut_le _)

theorem late_ge (M : ℕ) (h : j ∈ L.deferred i) : L.T + M ≤ L.whenOld M i j := by
  rw [whenOld,ite_eq_left h];exact L.later_ge _ _

theorem early_late (M : ℕ) (hi : j ∉ L.deferred i) (hk : y ∈ L.deferred k) :
    L.whenOld M i j + (L.job i j).p ≤ L.whenOld M k y :=
  (L.early_le M hi).trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (L.late_ge _ hk))

theorem late_order (M : ℕ) (hi : j ∈ L.deferred i) (hk : y ∈ L.deferred k) (he : i < k) :
    L.whenOld M i j + (L.job i j).p ≤ L.whenOld M k y := by
  rw [whenOld,whenOld,ite_eq_left hi,ite_eq_left hk,later,later,add_assoc]
  exact add_le_add le_rfl ((add_le_add le_rfl (L.job_cap i j)).trans (prior_order reserve_nn he))

theorem early_order (M : ℕ) (hi : j ∉ L.deferred i) (he : i < k) :
    L.whenOld M i j + (L.job i j).p ≤ L.whenOld M k y :=
  (L.early_fits M hi).2.trans ((L.ordered he).trans
    ((L.job_release k y).1.trans (L.old_start _ _ _)))

theorem old_apart (M : ℕ) (hne : (i,j) ≠ (k,y)) :
    L.whenOld M i j + (L.job i j).p ≤ L.whenOld M k y ∨
    L.whenOld M k y + (L.job k y).p ≤ L.whenOld M i j := by
  by_cases hi : j ∈ L.deferred i
  · by_cases hk : y ∈ L.deferred k
    · rcases lt_trichotomy i k with h|rfl|h
      · exact Or.inl (L.late_order M hi hk h)
      · exact False.elim (hne (Prod.ext rfl ((L.rounds i).pack.late_unique hi hk)))
      · exact Or.inr (L.late_order M hk hi h)
    · exact Or.inr (L.early_late M hk hi)
  by_cases hk : y ∈ L.deferred k
  · exact Or.inl (L.early_late M hi hk)
  rcases lt_trichotomy i k with h|rfl|h
  · exact Or.inl (L.early_order M hi h)
  · have hd := (L.rounds i).pack.separate hi hk (fun he => hne (Prod.ext rfl he))
    rw [whenOld,whenOld,ite_eq_right hi,ite_eq_right hk,job_p,job_p]
    simp only [Zoom.time,zoom,add_assoc,←mul_add]
    exact hd.imp (fun he => add_le_add le_rfl (mul_le_mul_of_nonneg_left he (power_pos _).le))
      (fun he => add_le_add le_rfl (mul_le_mul_of_nonneg_left he (power_pos _).le))
  · exact Or.inr (L.early_order M hk h)

theorem train_order {j y : Fin M} (h : j < y) : L.trainTime j + 1 ≤ L.trainTime y := by
  rw [trainTime,trainTime,add_assoc]
  exact add_le_add le_rfl (prior_order (fun _ => zero_le_one) h)

theorem old_new (i : Fin q) (x : Role) (j : Fin M) :
    L.whenOld M i x + (L.job i x).p ≤ L.trainTime j ∨
    L.trainTime j + 1 ≤ L.whenOld M i x := by
  by_cases hi : x ∈ L.deferred i
  · exact Or.inr ((L.train_upper j).trans (L.late_ge M hi))
  · exact Or.inl ((L.early_le M hi).trans (L.train_le j))

theorem disjoint (M : ℕ) : Apart (size (L.data M)) (L.whenRun M) := by
  rintro (⟨i,x⟩|i) (⟨j,y⟩|j) h
  · exact L.old_apart M (fun e => h (congrArg Sum.inl e))
  · exact L.old_new _ _ _
  · exact (L.old_new _ _ _).symm
  · rcases lt_or_gt_of_ne (show i ≠ j from fun e => h (congrArg Sum.inr e)) with e|e
    · exact Or.inl (L.train_order e)
    · exact Or.inr (L.train_order e)

end Layout
end OFT.Pair
