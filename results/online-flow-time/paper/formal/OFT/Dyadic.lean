module

public import OFT.Base
public import Mathlib.Data.Int.Log

/-! Dyadic classes are integers. No lower bound on job lengths is used. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

def dy (k : ℤ) : ℝ := (2:ℝ)^k
def level (a : ℝ) := Int.log 2 a

theorem dy_pos (k : ℤ) : 0 < dy k := zpow_pos (by norm_num : (0:ℝ) < 2) k
theorem dy_mono : Monotone dy :=
  fun _ _ h => zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
theorem dy_strict : StrictMono dy :=
  fun _ _ h => zpow_lt_zpow_right₀ (by norm_num : (1:ℝ) < 2) h

theorem level_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : level a ≤ level b :=
  Int.log_mono_right ha hab

theorem dy_level {a : ℝ} (ha : 0 < a) : dy (level a) ≤ a := by
  simpa [dy,level] using Int.zpow_log_le_self (by decide : 1 < 2) ha

theorem level_lt (a : ℝ) : a < dy (level a + 1) := by
  simpa [dy,level] using Int.lt_zpow_succ_log_self (by decide : 1 < 2) a

@[simp] theorem dy_succ (k : ℤ) : dy (k+1) = 2*dy k := by
  rw [dy,dy,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm]

theorem dy_sub (k i : ℤ) : dy (k-i) = dy k / dy i :=
  zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0) _ _

theorem dy_neg (k : ℤ) : dy (-k) = (dy k)⁻¹ := zpow_neg ..

/-- Finite gaps in the set of classes only decrease the sum. -/
theorem dy_sum (S : Finset ℤ) (k : ℤ) (hk : ∀ i ∈ S, i ≤ k) :
    ∑ i ∈ S, dy i ≤ 2*dy k := by
  induction S using Finset.strongInductionOn generalizing k
  next S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty];exact mul_nonneg (by norm_num) (dy_pos _).le
    let i := S.max' h
    have hi : i ∈ S := S.max'_mem h
    have h' (j : ℤ) (hj : j ∈ S.erase i) : j ≤ i-1 := by
      have he : j < i := lt_of_le_of_ne (le_max' S _ (mem_erase.mp hj).2) (mem_erase.mp hj).1
      omega
    have he := ih _ (erase_ssubset hi) _ h'
    rw [←dy_succ,sub_add_cancel] at he
    rw [← sum_erase_add _ dy hi]
    linarith [dy_mono (hk i hi)]

theorem dy_ratio (S : Finset ℤ) (k : ℤ) :
    ∑ i ∈ S with k ≤ i, dy k / dy i ≤ 2 := by
  let U := S.filter (k ≤ ·)
  have hi : Set.InjOn (fun i => k-i) (↑U : Set ℤ) :=
    fun _ _ _ _ e => sub_right_injective e
  have he : ∀ j ∈ U.image (fun i => k-i), j ≤ 0 := by
    intro j hj
    obtain ⟨i,hm,rfl⟩ := mem_image.mp hj
    exact sub_nonpos.mpr (mem_filter.mp hm).2
  have h := dy_sum _ _ he
  rw [sum_image hi] at h
  simp only [dy_sub] at h
  simpa [U,show dy 0 = 1 by simp [dy]] using h

end OFT
