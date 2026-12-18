import RP.SF18.TierCount
namespace RSF.Tier
noncomputable section
open Finset Module Submodule Contacts
open scoped Classical
variable {I K R M N O : Type} [DecidableEq I] [DecidableEq K]
    [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
    [AddCommGroup N] [Module Bit N] [FiniteDimensional Bit N]
    {v : I → M} {col : I → K} {A Z : Finset I} {D T B : Finset R} {lo hi : R → I}
    {w : I → ℚ} {m y : R → ℚ} [LinearOrder O] {ord : I → O}


def rate (n : ℚ) : ℚ :=
  1/5 + (2/15)*(if 1 ≤ n then 1 else 0) + (2/3)*(if 2 ≤ n then 1 else 0)

theorem rate_bounds (n : ℚ) : 0 < rate n ∧ rate n ≤ 1 := by
  unfold rate
  split_ifs <;> norm_num

theorem rate_mono {a b : ℚ} (h : a ≤ b) : rate a ≤ rate b := by
  unfold rate
  split_ifs <;> linarith

/-- m is four times the claimed share to keep the old gross-charge interface. -/
structure Schedule (D : Finset R) (lo hi : R → I) (Z : Finset I)
    (w : I → ℚ) (y m : R → ℚ) : Prop where
  positive : ∀ j ∈ D, 0 < w (lo j)
  cheaper : ∀ j ∈ D, w (lo j) ≤ w (hi j)
  time : ∀ j ∈ D, 0 ≤ y j
  cap : ∀ j ∈ D, m j ≤ 4*rate (tag Z lo hi j)
  noReuse : ∀ i ∈ D.image lo, ∑ j ∈ D.filter (fun j => lo j = i), y j ≤ w i

def receipt (T : Finset R) (lo hi : R → I) (Z : Finset I) (i : I) : ℚ :=
  1/5 + (2/15)*(if i ∈ (up T lo hi Z 1).image lo then 1 else 0) +
    (2/3)*(if i ∈ (up T lo hi Z 2).image lo then 1 else 0)

theorem collect {j : R} (hj : j ∈ T) :
    rate (tag Z lo hi j) ≤ receipt T lo hi Z (lo j) := by
  have ht (t : ℚ) : t ≤ tag Z lo hi j → lo j ∈ (up T lo hi Z t).image lo :=
    fun h => mem_image.mpr ⟨_,mem_above.mpr ⟨hj,h⟩,rfl⟩
  have hs (t : ℚ) : (if t ≤ tag Z lo hi j then (1:ℚ) else 0) ≤
      (if lo j ∈ (up T lo hi Z t).image lo then 1 else 0) := by
    by_cases h : t ≤ tag Z lo hi j
    · rw [ite_eq_left h,ite_eq_left (ht t h)]
    rw [ite_eq_right h]
    split <;> norm_num
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hs 1) (by norm_num)))
    (mul_le_mul_of_nonneg_left (hs 2) (by norm_num))

theorem collected :
    (∑ i ∈ D.image lo,receipt D lo hi Z i) =
    1/5*((D.image lo).card:ℚ) + 2/15*((up D lo hi Z 1).image lo).card +
    2/3*((up D lo hi Z 2).image lo).card := by
  have he (t : ℚ) : (D.image lo).filter (fun i => i ∈ (up D lo hi Z t).image lo)
      = (up D lo hi Z t).image lo := by
    have hs : (up D lo hi Z t).image lo ⊆ D.image lo :=
      image_subset_image (filter_subset ..)
    ext a
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hs h,h⟩⟩
  simp only [receipt,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_boole,he]
  ring

namespace Schedule
variable (h : Schedule D lo hi Z w y m)
include h

theorem level (ht : T ⊆ D) (i : I) (hs : i ∈ T.image lo) :
    ∑ j ∈ T.filter (fun j => lo j=i), Dues.density lo w m y j ≤
      4*receipt T lo hi Z i := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  have hp := h.positive _ (ht hj)
  have hr := (rate_bounds _).1.trans_le (collect (Z:=Z) (lo:=lo) (hi:=hi) hj)
  have h1 := h.noReuse (lo j) (mem_image.mpr ⟨j,ht hj,rfl⟩)
  have hy : ∑ s ∈ T.filter (fun k => lo k = lo j), y s ≤ w (lo j) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ht)
      (fun _ hw _ => h.time _ (mem_filter.mp hw).1)).trans h1
  apply le_of_mul_le_mul_right _ hp
  apply le_trans _ (mul_le_mul_of_nonneg_left hy (by positivity))
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro i hi'
  obtain ⟨he,heq⟩ := mem_filter.mp hi'
  rw [Dues.density,heq,div_mul_cancel₀ _ hp.ne']
  apply mul_le_mul_of_nonneg_right _ (h.time _ (ht he))
  apply (h.cap i (ht he)).trans
  rw [← heq]
  exact mul_le_mul_of_nonneg_left (collect he) (by norm_num)

theorem price_level (ht : T ⊆ D) (a : Across v col A Z D lo hi ord) :
    ∑ j ∈ T, Dues.density lo w m y j ≤ 4*(dim (rows (pairSum v lo hi) T):ℚ) := by
  have he := sum_le_sum (s:=T.image lo) (h.level ht)
  rw [sum_fiberwise_of_maps_to (fun _ hj => mem_image_of_mem lo hj),← mul_sum,collected] at he
  exact he.trans (mul_le_mul_of_nonneg_left (a.mono ht).density_cap (by norm_num))
end Schedule
end
end RSF.Tier

