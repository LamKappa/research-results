module

public import OFT.Round

/-! Geometric separation, without assuming that the algorithm itself
is scale invariant. Round indices start at zero. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Finset

variable {q : ℕ}
def power (i : Fin q) : ℝ := 4 * (2048:ℝ)^(q-1-i.val)
def scaleSum (q : ℕ) := ∑ i : Fin q, power i

theorem power_int (i : Fin q) : NatTime (power i) :=
  ⟨4 * 2048^(q-1-i.val),by simp [power]⟩

theorem power_lb (i : Fin q) : 4 ≤ power i := by
  unfold power
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

theorem power_pos (i : Fin q) : 0 < power i := lt_of_lt_of_le (by norm_num) (power_lb _)

theorem power_dec {i j : Fin q} (he : i < j) : 2048*power j ≤ power i := by
  have hn : q-1-j.val+1 ≤ q-1-i.val := by omega
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2048) hn
  rw [pow_succ] at h
  unfold power;linarith

theorem tail_decay (S : Finset (Fin q)) (i : Fin q) (he : ∀ j ∈ S, i < j) :
    2047*(∑ j ∈ S, power j) ≤ power i := by
  induction S using Finset.strongInductionOn generalizing i
  next S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simpa [h] using (power_pos i).le
    let j := S.min' h
    have hj : j ∈ S := S.min'_mem h
    have hh (k : Fin q) (hk : k ∈ S.erase j) : j < k :=
      lt_of_le_of_ne (S.min'_le k (mem_erase.mp hk).2) (mem_erase.mp hk).1.symm
    have hd := ih _ (erase_ssubset hj) _ hh
    rw [←sum_erase_add _ power hj]
    linarith [power_dec (he j hj)]

theorem prior_order {ι : Type} [Fintype ι] [LinearOrder ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {i j : ι} (h : i < j) : prior univ p i + p i ≤ prior univ p j := by
  rw [prior,prior,add_comm,←sum_insert (by simp : i ∉ (univ : Finset ι).filter (· < i))]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hp i)
  refine insert_subset (by simp [h]) ?_
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans h⟩

theorem split_at {ι : Type} [Fintype ι] [LinearOrder ι] (p : ι → ℝ) (i : ι) :
    (∑ j, p j) = prior univ p i + p i + ∑ j with i < j, p j := by
  let S := univ.filter fun j => j ≤ i
  have he : S = insert i (univ.filter (· < i)) := by
    ext j
    simp only [S,mem_filter,mem_univ,true_and,mem_insert]
    exact le_iff_eq_or_lt
  have hh : ∑ j ∈ S, p j = prior univ p i + p i := by
    rw [he,sum_insert (by simp),add_comm];rfl
  have h := sum_filter_add_sum_filter_not (s:=univ) (fun j => j ≤ i) p
  simp only [not_le] at h
  rw [←h,←hh]

end OFT.Pair
