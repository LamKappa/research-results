import RP.SF85.Spread
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Z A S J K : Finset ι} {i j : ι}
    {y b : ι → ℚ} {levels sub bottom : Finset ℚ} {t u c δ γ : ℚ}


def binAt (b : ι → ℚ) (Z : Finset ι) (t : ℚ) := Z.filter fun i => b i=t

omit [DecidableEq ι] in
theorem bin_iff : i ∈ binAt b Z t ↔ i ∈ Z ∧ b i=t := mem_filter
omit [DecidableEq ι] in
theorem bin_sub (b : ι → ℚ) (Z : Finset ι) (t : ℚ) : binAt b Z t ⊆ Z := filter_subset _ _
theorem bin_add (b : ι → ℚ) (Z A : Finset ι) (t : ℚ) :
    binAt b (Z ∪ A) t=binAt b Z t ∪ binAt b A t := filter_union _ _ _

def levelsBelow (levels : Finset ℚ) (t : ℚ) := levels.filter (· < t)
def heightAt (levels : Finset ℚ) (t : ℚ) := ∑ u ∈ levelsBelow levels t,u
def before (levels : Finset ℚ) (t : ℚ) := peak id (levelsBelow levels t)

structure SideScale (Z : Finset ι) (y b : ι → ℚ) (levels : Finset ℚ) (γ : ℚ) : Prop where
  gap : 0 < γ ∧ γ ≤ 1/2
  active : ∀ t ∈ levels,0 < t
  double : ∀ t ∈ levels,∀ u ∈ levels,t<u → 2*t ≤ u
  place : ∀ i ∈ Z,b i ∈ levels
  positive : ∀ i ∈ Z,0 < y i
  covers : ∀ i ∈ Z,y i ≤ b i
  rate : ∀ i ∈ Z,∀ t ∈ levels,t<b i → t ≤ γ*y i

theorem before_nn (levels : Finset ℚ) (t : ℚ) : 0 ≤ before levels t := peak_nn ..
theorem before_le (hu : u ∈ levels) (h : u<t) : u ≤ before levels t :=
  le_peak id (mem_filter.mpr ⟨hu,h⟩)

theorem twice_peak {S : Finset ℚ} (hs : S ⊆ levels)
    (hp : ∀ t ∈ levels,0 < t) (h2 : ∀ t ∈ levels,∀ u ∈ levels,t<u → 2*t ≤ u) :
    ∑ t ∈ S,t ≤ 2*peak id S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | h
    · exact sum_empty.trans_le (by have := peak_nn (id : ℚ → ℚ) ∅;positivity)
    let a := S.max' h
    have ha := S.max'_mem h
    have h1 : peak id (S.erase a) ≤ a/2 := by
      apply peak_le (half_pos (hp _ (hs ha))).le
      intro u hu
      obtain ⟨hne,he⟩ := mem_erase.mp hu
      have ht : u<a := lt_of_le_of_ne (S.le_max' _ he) hne
      exact (le_div_iff₀' (by norm_num : (0:ℚ)<2)).mpr (h2 _ (hs he) _ (hs ha) ht)
    have h3 := ih _ (erase_ssubset ha) ((erase_subset a _).trans hs)
    have h4 : a ≤ peak id S := le_peak id ha
    rw [← sum_erase_add _ _ ha]
    linarith only [h1,h3,h4]

namespace SideScale
variable (s : SideScale Z y b levels γ)
include s

omit [DecidableEq ι] in
theorem subscale (hs : A ⊆ Z) : SideScale A y b levels γ :=
  ⟨s.gap,s.active,s.double,fun _ h => s.place _ (hs h),fun _ h => s.positive _ (hs h),
    fun _ h => s.covers _ (hs h),fun _ h => s.rate _ (hs h)⟩

omit [DecidableEq ι] in
theorem left (hi : i ∈ Z) : before levels (b i) ≤ γ*y i :=
  peak_le (mul_nonneg s.gap.1.le (s.positive _ hi).le)
    (fun _ h => s.rate _ hi _ (mem_filter.mp h).1 (mem_filter.mp h).2)

omit [DecidableEq ι] in
theorem lower (hi : i ∈ Z) : heightAt levels (b i) ≤ 2*γ*y i :=
  (twice_peak (filter_subset _ _) s.active s.double).trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (s.left hi) (by norm_num))

omit [DecidableEq ι] in
theorem height_nn (hs : sub ⊆ levels) (t) : 0 ≤ heightAt sub t :=
  sum_nonneg fun _ h => (s.active _ (hs (mem_filter.mp h).1)).le

omit [DecidableEq ι] in
theorem height_mono (hs : sub ⊆ levels) (t) : heightAt sub t ≤ heightAt levels t :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
    (fun _ h _ => (s.active _ (mem_filter.mp h).1).le)

omit [DecidableEq ι] in
theorem weight_bins (f : ι → ℚ) : (∑ t ∈ levels,∑ i ∈ binAt b Z t,f i) = ∑ i ∈ Z,f i :=
  sum_fiberwise_of_maps_to s.place f
end SideScale

end
end R85.Net

