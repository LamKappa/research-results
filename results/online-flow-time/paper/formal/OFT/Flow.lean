module

public import OFT.Model
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The cost primitive is the sum of completion minus release, not an
extra queue inequality. Connect it to the Lebesgue integral once. -/

@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory Finset Set Filter
variable {ι : Type} [Fintype ι] {A B : Run ι} {r p : ι → ℝ}

def strip (a b : ℝ) : ℝ → ℝ := (Set.Ico a b).indicator 1

theorem strip_at (a b t : ℝ) : strip a b t = if a ≤ t ∧ t < b then 1 else 0 := by
  simp [strip, Set.indicator,Set.mem_Ico]

theorem strip_int (a b : ℝ) : Integrable (strip a b) volume := by
  unfold strip
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const measure_Ico_lt_top.ne

theorem strip_eval (a b : ℝ) (h : a ≤ b) : (∫ t, strip a b t) = b-a := by
  unfold strip
  rw [integral_indicator_one measurableSet_Ico, Real.volume_real_Ico, max_eq_left (by linarith)]

theorem Run.queue_eq (A : Run ι) (r : ι → ℝ) :
    A.queue r = fun t => ∑ i, strip (r i) (A.C i) t := by
  ext t; simp only [Run.queue_count,strip_at]

theorem Run.queue_integrable (A : Run ι) (r : ι → ℝ) : Integrable (A.queue r) volume := by
  rw [Run.queue_eq]
  exact integrable_finsetSum _ fun _ _ => strip_int _ _

theorem Feasible.flow_eq (h : Feasible r p A) : A.flow r = ∫ t, A.queue r t := by
  rw [Run.queue_eq,integral_finsetSum _ (fun i _ => strip_int (r i) (A.C i))]
  exact sum_congr rfl fun i _ => (strip_eval _ _ (h.finish_gt i).le).symm

theorem flow_compare (ha : Feasible r p A) (hb : Feasible r p B) (K : ℝ)
    (h : ∀ᵐ t ∂volume, A.queue r t ≤ K * B.queue r t) :
    A.flow r ≤ K * B.flow r := by
  rw [ha.flow_eq,hb.flow_eq,← integral_const_mul]
  exact integral_mono_ae (A.queue_integrable r) ((B.queue_integrable r).const_mul K) h

theorem flow_compare_away (ha : Feasible r p A) (hb : Feasible r p B) (K : ℝ)
    (E : Finset ℝ) (h : ∀ t, t ∉ E → A.queue r t ≤ K * B.queue r t) :
    A.flow r ≤ K * B.flow r := by
  apply flow_compare ha hb
  have hnull : volume (↑E : Set ℝ) = 0 := E.finite_toSet.measure_zero _
  have hfin : ∀ᵐ t ∂volume, t ∉ E := by
    rw [ae_iff]
    simp only [not_not]
    exact hnull
  filter_upwards [hfin] with t ht
  exact h t ht

theorem area_floor {f : ℝ → ℝ} (hi : Integrable f volume)
    (hn : ∀ t, 0 ≤ f t) {a b d : ℝ} (hab : a ≤ b)
    (h : ∀ t, a ≤ t → t < b → d ≤ f t) :
    (b-a)*d ≤ ∫ t, f t := by
  rw [mul_comm,← strip_eval a b hab,← integral_const_mul]
  refine integral_mono ((strip_int a b).const_mul _) hi ?_
  intro t
  dsimp
  rw [strip_at]
  split
  · rename_i e; simpa using h t e.1 e.2
  · simpa using hn t

theorem flow_floor (ha : Feasible r p A) {a b d : ℝ} (hab : a ≤ b)
    (h : ∀ t, a ≤ t → t < b → d ≤ A.queue r t) :
    (b-a)*d ≤ A.flow r := by
  rw [ha.flow_eq]
  exact area_floor (A.queue_integrable r) (A.queue_nonneg r) hab h

end OFT
