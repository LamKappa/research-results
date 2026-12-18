import RP.SF85.Usual
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}


def risk (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (r : Era V E) (J : Finset V) :=
  ε*(count g P F r J:ℚ) +
    (if r.finish ≤ ε*age g P F T J then (1:ℚ) else 0) +
    (if r.finish ≤ side^widePeriods*age g P F T J then 1/(limit:ℚ) else 0)

def reserve (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (r : Era V E) (C : Finset V) :=
  ∑ J with chamber g r J = C, risk g P F T r J

theorem limit_pos : 0 < (limit:ℚ) := by exact_mod_cast Nat.pow_pos (by decide : 0 < baseRank)
theorem eps_pos : 0 < ε := by norm_num [ε]

theorem risk_nn (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (r : Era V E) (J : Finset V) : 0 ≤ risk g P F T r J := by
  unfold risk
  exact add_nonneg (add_nonneg (mul_nonneg eps_pos.le (Nat.cast_nonneg _))
    (by split <;> norm_num)) (by split; exact (one_div_nonneg.mpr limit_pos.le); exact le_rfl)

theorem reserve_nn (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (r : Era V E) (C : Finset V) : 0 ≤ reserve g P F T r C :=
  sum_nonneg fun _ _ => risk_nn _ _ _ _ _ _

theorem still_usual (h : reserve g P F T r C < 1) : usual g P F T r C := by
  by_contra hn
  obtain ⟨J,hJ,he⟩ := exception_item hn
  have h1 : risk g P F T r J < 1 := lt_of_le_of_lt
    (single_le_sum (f:=risk g P F T r) (fun _ _ => risk_nn _ _ _ _ _ _)
      (mem_filter.mpr ⟨mem_univ _,hJ⟩)) h
  have h2 : 0 ≤ (if r.finish ≤ side^widePeriods*age g P F T J then 1/(limit:ℚ) else 0) := by
    split; exact one_div_nonneg.mpr limit_pos.le; exact le_rfl
  unfold risk at h1
  rcases he with hgt|hgt
  · have h3 : side ≤ count g P F r J := by unfold side; exact_mod_cast hgt.le
    split at h1 <;> linarith only [h1,h2,side_scale,mul_le_mul_of_nonneg_left h3 eps_pos.le]
  · have h3 : r.finish ≤ ε*age g P F T J := by
      have hh := mul_le_mul_of_nonneg_left hgt.le eps_pos.le
      rwa [← mul_assoc,side_scale,one_mul] at hh
    rw [ite_eq_left h3] at h1
    linarith only [h1,h2,mul_nonneg eps_pos.le (Nat.cast_nonneg (α:=ℚ) (count g P F r J))]

theorem not_full (hs : Floor T s) (hr : r ∈ T) (h : reserve g P F T r C < 1)
    (l : Shift) : (roster g P F T s l r C).card ≤ limit := by
  let S := roster g P F T s l r C
  have hsub : S ⊆ univ.filter fun J => chamber g r J=C :=
    fun _ hj => mem_filter.mpr ⟨mem_univ _,(oversized_pop hs hr hj).2⟩
  have h1 : ∑ _J ∈ S, 1/(limit:ℚ) ≤ reserve g P F T r C := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => risk_nn _ _ _ _ _ _))
    intro J hj
    rw [risk,ite_eq_left (oversized_pop hs hr hj).1]
    exact le_add_of_nonneg_left (add_nonneg (mul_nonneg eps_pos.le (Nat.cast_nonneg _))
      (by split <;> norm_num))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at h1
  have h2 := (div_lt_iff₀ limit_pos).mp (h1.trans_lt h)
  rw [one_mul] at h2
  exact_mod_cast h2.le

end Era
end
end R85

