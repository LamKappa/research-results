import RP.SF167.SideScale
import RP.SF167.Pouches
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Z A S J K : Finset ι} {i j : ι}
    {y b : ι → ℚ} {levels sub bottom : Finset ℚ} {t u c δ γ : ℚ}


namespace RootBand
variable {Ω N h : ℕ} {T : ℚ}

def top (T : ℚ) (Ω j : ℕ) := T/(Ω:ℚ)^j
def missing (Z : Finset ι) (y : ι → ℚ) (T : ℚ) (Ω j : ℕ) :=
  Z.filter fun i => top T Ω (j+1) < y i ∧ y i ≤ top T Ω j

theorem top_pos (hT : 0 < T) (hΩ : 1 ≤ Ω) (n : ℕ) : 0 < top T Ω n := by
  have hp : (1:ℚ) ≤ Ω := by exact_mod_cast hΩ
  unfold top
  positivity

theorem divide (T : ℚ) (Ω j : ℕ) : top T Ω (j+1) = top T Ω j/Ω := by
  rw [top,top,pow_succ,div_mul_eq_div_div]

theorem order (hT : 0 ≤ T) (hΩ : 1 ≤ Ω) : Antitone (top T Ω) := by
  have hp : (1:ℚ) ≤ Ω := by exact_mod_cast hΩ
  exact fun _ _ h => div_le_div_of_nonneg_left hT (by positivity)
    (pow_le_pow_right₀ hp h)

omit [DecidableEq ι] in
theorem miss_disjoint (Z : Finset ι) (y : ι → ℚ) (hT : 0 ≤ T) (hΩ : 1 ≤ Ω)
    {m n : ℕ} (h : m<n) : Disjoint (missing Z y T Ω m) (missing Z y T Ω n) := by
  apply disjoint_left.mpr
  intro i hm hn
  exact (mem_filter.mp hm).2.1.not_ge ((mem_filter.mp hn).2.2.trans (order hT hΩ h))

theorem choose_top (hT : 0 < T) (hΩ : 1 ≤ Ω) (hn : 1 ≤ (N:ℚ)*prec)
    (hy : ∀ i ∈ Z,0 < y i) (hs : ∑ i ∈ Z,y i ≤ T) :
    ∃ j < N,(∑ i ∈ missing Z y T Ω j,y i) ≤ prec*T := by
  have hd : (↑(range N) : Set ℕ).PairwiseDisjoint (missing Z y T Ω) := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with h|h
    · exact miss_disjoint _ _ hT.le hΩ h
    exact (miss_disjoint _ _ hT.le hΩ h).symm
  have hl : (∑ j ∈ range N,∑ i ∈ missing Z y T Ω j,y i) ≤ T := by
    rw [←sum_biUnion hd]
    exact (sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr (fun _ _ => filter_subset _ _))
      (fun _ hi _ => (hy _ hi).le)).trans hs
  have h0 : 0 < N := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hn;norm_num at hn
  by_contra! h
  have ht := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr h0.ne')
    (fun j hj => h j (mem_range.mp hj))
  rw [sum_const,nsmul_eq_mul,card_range,←mul_assoc] at ht
  exact ht.not_ge (hl.trans (le_mul_of_one_le_left hT.le hn))
end RootBand

end
end R67.Net
