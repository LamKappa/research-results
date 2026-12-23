module

public import OFT.PairCost

/-! Theorem 6 uses only determinism on a given set of labels. A policy
that fails to complete some input already incurs infinite cost. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Finset
open scoped ENNReal Classical

variable {ι : Type} [Fintype ι] {q M : ℕ} {C : ℝ}

structure Deterministic (ι : Type) [Fintype ι] where
  run : Data ι → Run ι
  physical : ∀ D, Attempt false (release D) (size D) (run D)
  feedback : ∀ D E, Feasible (release D) (size D) (run D) →
    Feasible (release E) (size E) (run E) → ∀ t, Public D E t → BlindUntil (run D) (run E) t

theorem fixed_labels {q M : ℕ} :
    Fintype.card (Jobs q M) = 3*q + M := by
  simp [Jobs,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]

theorem Deterministic.gap (A : Deterministic (Jobs q M)) (hc : 0 ≤ C)
    (h : C * offlineCap q M < onlineFloor q M) :
    ∃ D, ENNReal.ofReal (C*opt (release D) (size D)) < (A.run D).eFlow (release D) := by
  by_cases hn : ∀ D, (A.run D).eFlow (release D) < ⊤
  · have good (D : Data (Jobs q M)) : Feasible (release D) (size D) (A.run D) :=
      ((A.physical D).success (fun i => (D i).nr.nn) (fun i => (D i).pn) (hn D)).1
    let P : Agent (Jobs q M) := ⟨A.run,good,fun D E => A.feedback D E (good D) (good E)⟩
    obtain ⟨D,hd⟩ := fixed_gap P hc h
    have ho : 0 ≤ opt (release D) (size D) := by
      have he := opt_eq (input D).toInstance
      rw [input_p] at he
      exact ((srpt_feasible (input D).toInstance).cost_nn).trans_eq he.symm
    refine ⟨D,?_⟩
    rw [(good D).eFlow]
    exact (ENNReal.ofReal_lt_ofReal_iff ((mul_nonneg hc ho).trans_lt hd)).mpr hd
  · push Not at hn
    obtain ⟨D,hD⟩ := hn
    exact ⟨D,lt_of_lt_of_le ENNReal.ofReal_lt_top hD⟩

/-- A concrete strict violation of two with just three old rounds. -/
theorem strict_two (A : Deterministic (Jobs 3 M)) (h : 18*1021*scaleSum 3 < (M:ℝ)) :
    ∃ D, ENNReal.ofReal (2*opt (release D) (size D)) < (A.run D).eFlow (release D) := by
  refine A.gap (by norm_num) ?_
  unfold onlineFloor offlineCap;push_cast;linarith

theorem loss (C : ℝ) (hc : 0 ≤ C) (h3 : C < 3) :
    ∃ q M : ℕ, 0 < q ∧ 0 < M ∧ ∀ A : Deterministic (Jobs q M),
      ∃ D, ENNReal.ofReal (C*opt (release D) (size D)) < (A.run D).eFlow (release D) := by
  obtain ⟨q,M,hq,hM,h⟩ := amplify hc h3
  exact ⟨q,M,hq,hM,fun A => A.gap hc h⟩

end OFT.Pair
namespace OFT
open scoped ENNReal
open Pair

/-- Choose the number 3q + M of jobs before the deterministic
policy. The public bound 47/19 and integrality are fields of Offer.
The actual input is then chosen separately for each fixed policy. -/
theorem T6 {δ : ℝ} (hδ : 0 < δ) :
    ∃ q M : ℕ, 0 < q ∧ 0 < M ∧ Fintype.card (Jobs q M) = 3*q+M ∧
      ∀ A : Deterministic (Jobs q M), ∃ D,
        ENNReal.ofReal ((3-δ)*opt (release D) (size D)) < (A.run D).eFlow (release D) := by
  obtain ⟨q,M,hq,hM,h⟩ := loss (max (3-δ) 0) (le_max_right ..)
    (max_lt (by linarith) (by norm_num))
  refine ⟨q,M,hq,hM,fixed_labels,?_⟩
  intro A
  obtain ⟨D,hD⟩ := h A
  have ho : 0 ≤ opt (release D) (size D) := by
    have he := opt_eq (input D).toInstance
    rw [input_p] at he
    exact ((srpt_feasible (input D).toInstance).cost_nn).trans_eq he.symm
  exact ⟨D,lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left ..) ho)) hD⟩

end OFT
