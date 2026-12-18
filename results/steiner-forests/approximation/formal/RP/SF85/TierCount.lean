import RP.SF85.TierEdges
namespace R85.Tier
noncomputable section
open Finset Module Submodule Contacts
open scoped Classical
variable {I K R M N O : Type} [DecidableEq I] [DecidableEq K]
    [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
    [AddCommGroup N] [Module Bit N] [FiniteDimensional Bit N]
    {v : I → M} {col : I → K} {A Z : Finset I} {D T B : Finset R} {lo hi : R → I}
    {w : I → ℚ} {m y : R → ℚ} [LinearOrder O] {ord : I → O}

namespace Across
variable (a : Across v col A Z D lo hi ord)
include a

theorem all_count :
    (D.image lo).card + 2*dim (rows (pairSum v lo hi) (up D lo hi Z 1)) +
    2*dim (rows (pairSum v lo hi) (up D lo hi Z 2)) ≤
    5*dim (rows (pairSum v lo hi) D) := by
  let f := pairSum v lo hi
  obtain ⟨B,hB,hI,hs,ht⟩ := greedy_rank ⊥ f (tag Z lo hi) D
  simp only [Indep,sup_bot_eq] at hI hs ht
  have he : dim (rows f D) = B.card := by
    rw [hs,hI]
    simp [dim]
  have hb (t : ℚ) : dim (rows f (up D lo hi Z t)) ≤ (up B lo hi Z t).card := by
    unfold up
    rw [ht t]
    exact dim_rows_le _ _
  have hn := (dim_mono (a.span_nodes hB hs.le)).trans (dim_rows_le _ _)
  have hmark : Set.InjOn col ((nodes D lo hi ∩ Z : Finset I) : Set I) :=
    a.mark.mono (fun _ h => (mem_inter.mp h).2)
  have hm := (a.toFactors.mono a.included).mass_bound inter_subset_left hmark
  have hh := node_budget hB lo hi Z
  have hu := a.omit_top
  have h1 := hb 1
  have h2 := hb 2
  unfold f at *
  omega

theorem first_count :
    ( (up D lo hi Z 1).image lo).card +
      2*dim (rows (pairSum v lo hi) (up D lo hi Z 2)) ≤
        3*dim (rows (pairSum v lo hi) (up D lo hi Z 1)) := by
  have hh := (a.mono (show up D lo hi Z 1 ⊆ D from filter_subset ..)).all_count
  rw [up_again _ _ _ _ _ _ le_rfl,up_again _ _ _ _ _ _ (by norm_num)] at hh
  omega

theorem second_count : ((up D lo hi Z 2).image lo).card ≤
    dim (rows (pairSum v lo hi) (up D lo hi Z 2)) := by
  have hh := (a.mono (show up D lo hi Z 2 ⊆ D from filter_subset ..)).all_count
  rw [on_top,up_again _ _ _ _ _ _ le_rfl] at hh
  omega

theorem density_cap :
    (1/5:ℚ)*(D.image lo).card +
      (2/15:ℚ)*((up D lo hi Z 1).image lo).card +
      (2/3:ℚ)*((up D lo hi Z 2).image lo).card ≤
        dim (rows (pairSum v lo hi) D) := by
  have h : ((D.image lo).card:ℚ) + 2*dim (rows (pairSum v lo hi) (up D lo hi Z 1)) +
    2*dim (rows (pairSum v lo hi) (up D lo hi Z 2)) ≤
    5*dim (rows (pairSum v lo hi) D) := by exact_mod_cast a.all_count
  have h1 : (((up D lo hi Z 1).image lo).card:ℚ) +
      2*dim (rows (pairSum v lo hi) (up D lo hi Z 2)) ≤
        3*dim (rows (pairSum v lo hi) (up D lo hi Z 1)) := by exact_mod_cast a.first_count
  have h2 : (((up D lo hi Z 2).image lo).card:ℚ) ≤
    dim (rows (pairSum v lo hi) (up D lo hi Z 2)) := by exact_mod_cast a.second_count
  linarith only [h,h1,h2]
end Across
end
end R85.Tier

