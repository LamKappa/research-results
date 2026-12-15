import Candidate.Dispatch.Exposure
import Candidate.Dispatch.Ratios
import Candidate.Dispatch.Waiting

/-! Direct statement-level entry points for the seven theorems and
Lemma 1 of the fixed manuscript. Theorems 1 and 7 quantify dated rules.
For 2--6 the paper requires waiting until due. The original record
selectors use exactly the eligibility test of those schedules. -/
namespace OBP.Paper
open EF

/-- Theorem 1. At cap one, unit_input identifies the domain with Valid. -/
theorem theorem1 :
    Dispatch.Exact 1 (16/7) ∧
    ∀ A : Dispatch.Rule 1, A.First → ∀ xs (h : Valid xs),
      7 * (A.count xs (Dispatch.unit_input.mpr h) : ℝ) ≤
        7 * Dispatch.optimum xs + 9 * vol (xs : Bin) ∧
      7 * (Dispatch.optimum xs : ℝ) + 9 * vol (xs : Bin) ≤
        16 * Dispatch.optimum xs := by
  have h : Dispatch.Exact 1 (16/7) := Dispatch.timed_exact (.inl ⟨by norm_num,rfl⟩)
  refine ⟨h,?_⟩
  intro A hf xs hx
  obtain ⟨u,v⟩ := h.upper A hf xs (Dispatch.unit_input.mpr hx)
  exact ⟨by linarith only [u],by linarith only [v]⟩

/-- The stronger middle statement of Theorem 2, and the conclusion
of Lemma 1 and the three-class part of Theorem 4. -/
def VolumeBound (A : Online) : Prop :=
  ∀ xs, Valid xs → 7 * (cost A xs : ℝ) ≤ 7 * opt xs + 9 * vol (xs : Bin)

/-- Theorem 2. Realizability by the actual rule is an explicit premise. -/
theorem theorem2 {P : Batch.Pref} {A : Online} (act : Obeys A (Batch.select P)) :
    ((∃ C, Guarantee A (16/7) C) ↔ VolumeBound A) ∧
    (VolumeBound A ↔ Batch.MinTest P) ∧ (¬Batch.MinTest P → GapAbove A) := by
  obtain ⟨habs,hasym,gap⟩ := Batch.minima_characterization act
  have middle : VolumeBound A ↔ Batch.MinTest P := by
    constructor
    · intro h
      apply habs.mpr
      intro xs hv
      linarith only [h xs hv,(opt_pack hv).volume]
    · exact fun h => Batch.upper act ((Batch.equivalent P).mp h)
  exact ⟨hasym.symm.trans middle.symm,middle,gap⟩

/-- Theorem 3. The unrestricted item domain is unchanged. Each cutoff below
one third admits a fixed rule with a strict gap. -/
theorem theorem3 (θ : ℝ) :
    (∃ A, Obeys A (Micro θ)) ∧
    ((∀ A, Obeys A (Micro θ) → ∀ xs, Valid xs →
      (cost A xs : ℝ) ≤ 16/7 * opt xs) ↔ 1/3 ≤ θ) ∧
    (θ < 1/3 → ∃ A, Obeys A (Micro θ) ∧ GapAbove A ∧
      (16:ℝ)/7 < sInf {p : ℝ | ∃ C, Guarantee A p C}) := by
  refine ⟨⟨_,ff_micro θ⟩,threshold_absolute θ,?_⟩
  intro hθ
  obtain ⟨A,act,gap⟩ := cutoff_gap hθ
  exact ⟨A,act,gap,strict_ratio (any_of_choice act) gap⟩

/-- Lemma 1. Any-Fit supplies the pair inequality inside Protected. -/
theorem lemma1 {A : Online} (h : AnyFit A) (exposed : OneExposed A) :
    VolumeBound A := by
  apply structure_bound
  intro xs hv
  exact combine_pairwise (any_fit_pairs h hv) (exposed xs hv)
    (fun _ _ size thin t hb hc => ⟨size t hb hc,thin t hb hc⟩)

/-- Theorem 4. Uniform over all three-class ties. For two classes,
the witness may depend on the cutoff. -/
theorem theorem4 :
    (∃ A, Obeys A Classes) ∧
    (∀ A, Obeys A Classes → VolumeBound A) ∧
    (∀ p : ℝ, ∃ A, Obeys A (Binary.Two p) ∧ GapAbove A ∧
      (16:ℝ)/7 < sInf {v : ℝ | ∃ C, Guarantee A v C}) := by
  refine ⟨classes_bound.1,fun _ h => two_test_bound (tests_of_three (classes_three h)),?_⟩
  intro p
  obtain ⟨A,act,gap⟩ := two_class_gap p
  exact ⟨A,act,gap,strict_ratio (any_of_choice act) gap⟩

/-- Theorem 5. The earliest deadline is compared before insertion. -/
theorem theorem5 :
    (∃ A, IsEF A) ∧ ∀ A, IsEF A →
    (∀ xs, Valid xs → 3 * (cost A xs : ℝ) ≤ 3 * opt xs + 4 * vol (xs : Bin)) ∧
    ∀ p : ℝ, (Guarantee A p 0 ↔ 7/3 ≤ p) ∧ ((∃ C, Guarantee A p C) ↔ 7/3 ≤ p) :=
  ⟨EF.sharp.1,fun A h => ⟨EF.upper A h,exact_EF h⟩⟩

/-- Theorem 6. Equal loads are resolved in opening order. -/
theorem theorem6 :
    (∃ A, BF.IsBF A) ∧ ∀ A, BF.IsBF A → ∀ p : ℝ,
    (Guarantee A p 0 ↔ 27/10 ≤ p) ∧ ((∃ C, Guarantee A p C) ↔ 27/10 ≤ p) :=
  ⟨BF.exists_bf,fun _ h => BF.exact_BF h⟩

/-- Theorem 7. One rule per cap, required to act only on that domain.
Exact includes both volume inequalities and both optimality statements. -/
theorem theorem7 (η : ℝ) (positive : 0 < η) (_unit : η ≤ 1) :
    let r : ℝ := (max 2 ⌊1/η⌋₊ : ℕ)
    Dispatch.Exact η (2 + r/(r^2+r+1)) :=
  Dispatch.timed_exact (Param.curve_formula positive)

theorem one_third : Dispatch.Exact (1/3) (29/13) :=
  Dispatch.timed_exact (.inr ⟨3,by norm_num [Param.Band],by norm_num [Param.ratio]⟩)

theorem dispatch_targets : Dispatch.Targets := ⟨theorem1.1,theorem7⟩

end OBP.Paper
