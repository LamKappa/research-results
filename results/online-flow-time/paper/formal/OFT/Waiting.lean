module

public import OFT.Measured
public import OFT.Upper

/-! Equation (14) and its waiting-time consequence. The remaining
work of an unreleased job is zero. -/
@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {I J : Instance ι} {R S : Rule ι} {A B : Run ι}
  {r p : ι → ℝ}

theorem Feasible.cont (a : Feasible r p A) (i : ι) : Continuous (A.y i) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (a.mono i h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact a.speed i h
  · rw [abs_of_nonpos (sub_nonpos.mpr (a.mono i h)),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [a.speed i h]

def residual (I : Instance ι) (A : Run ι) (i : ι) (v : ℝ) :=
  if I.r i ≤ v then I.p i - A.y i v else 0

def workload (I : Instance ι) (A : Run ι) (v : ℝ) := ∑ i, residual I A i v

theorem Feasible.residual_formula (a : Feasible I.r I.p A) (i : ι) (v : ℝ) :
    residual I A i v = strip (I.r i) (A.C i) v * (I.p i - A.y i v) := by
  rw [strip_at,residual]
  by_cases h : I.r i ≤ v
  · by_cases e : v < A.C i
    · simp [h,e]
    · simp [h,e,(a.hits _ v).mpr (le_of_not_gt e)]
  · simp [h]

theorem Feasible.residual_int (a : Feasible I.r I.p A) (i : ι) :
    Integrable (residual I A i) volume := by
  have h : IntegrableOn (fun v => I.p i - A.y i v) (Set.Ico (I.r i) (A.C i)) volume :=
    (continuous_const.sub (a.cont i)).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have he : residual I A i = (Set.Ico (I.r i) (A.C i)).indicator (fun v => I.p i - A.y i v) := by
    funext v
    rw [a.residual_formula,strip_at]
    by_cases he : I.r i ≤ v ∧ v < A.C i <;> simp [Set.indicator,he]
  rw [he];exact (integrable_indicator_iff measurableSet_Ico).mpr h

theorem workload_formula (a : Feasible I.r I.p A) (v : ℝ) :
    workload I A v = (∑ i, if I.r i ≤ v then I.p i else 0) - ∑ i, A.y i v := by
  rw [workload,←sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases he : I.r i ≤ v
  · simp [residual,he]
  · simp [residual,he,a.start _ _ (le_of_not_ge he)]

theorem workload_same (a : Executes I R A) (b : Executes J S B) (hr : I.r = J.r)
    (hp : I.p = J.p) : workload I A = workload J B := by
  funext v
  have ha : Feasible J.r J.p A := by rw [←hr,←hp];exact a.feasible
  have hb : Feasible I.r I.p B := by rw [hr,hp];exact b.feasible
  rw [workload_formula a.feasible,workload_formula b.feasible,hr,hp]
  rcases le_or_gt 0 v with h|h
  · rw [show ∑ i, A.y i v = ∑ i, B.y i v from
      ((b.reach v h).work ha).antisymm ((a.reach v h).work hb)]
  · simp [fun i => ha.start i v (h.le.trans (J.rn i)),fun i => b.feasible.start i v (h.le.trans (J.rn i))]

def waits (I : Instance ι) (R : Rule ι) (A : Run ι) (i : ι) (v : ℝ) :=
  strip (I.r i) (A.C i) v - working I R A.y i v

def waitWork (I : Instance ι) (R : Rule ι) (A : Run ι) (i : ι) (v : ℝ) :=
  residual I A i v - servedWork I R A.y i v

theorem Feasible.wait_work (a : Feasible I.r I.p A) (R : Rule ι) (i : ι) (v : ℝ) :
    waitWork I R A i v = waits I R A i v * (I.p i-A.y i v) := by
  rw [waitWork,servedWork,a.residual_formula,waits,sub_mul]

theorem Feasible.wait_bit (a : Feasible I.r I.p A) (hr : R.Sound) (i : ι) (v : ℝ) :
    waits I R A i v = bit (i ∈ A.jobs I.r v ∧ R (I.board (atTime A.y v)) ≠ some i) := by
  have he : strip (I.r i) (A.C i) v = bit (i ∈ A.jobs I.r v) := by
    rw [strip_at,Run.mem_jobs,bit]; congr 1
  rw [waits,he,working]
  by_cases h : R (I.board (atTime A.y v)) = some i
  · have hm : i ∈ A.jobs I.r v := by
      rw [Instance.jobs_eq a]
      exact (hr _).2 _ h
    simp [hm,h]
  · simp [h]

theorem Executes.wait_time (a : Executes I R A) (hr : R.Sound) (hs : Stable I R) (i : ι) :
    Integrable (waits I R A i) volume ∧ (∫ v, waits I R A i v) = A.C i - I.r i - I.p i := by
  have h := (a.act_areas hr hs i).1
  refine ⟨(strip_int ..).sub h.1,?_⟩
  unfold waits
  rw [integral_sub (strip_int ..) h.1,h.2,strip_eval _ _ (a.feasible.finish_gt _).le]

theorem Executes.wait_weight (a : Executes I R A) (hr : R.Sound) (hs : Stable I R) (i : ι) :
    Integrable (waitWork I R A i) volume ∧
    (∫ v, waitWork I R A i v) = (∫ v, residual I A i v) - I.p i^2/2 := by
  have h := (a.act_areas hr hs i).2
  refine ⟨(a.feasible.residual_int i).sub h.1,?_⟩
  unfold waitWork
  rw [integral_sub (a.feasible.residual_int _) h.1,h.2]

/-- Equation (14), summed over all jobs. -/
theorem waiting_identity (a : Executes I R A) (hr : R.Sound) (hs : Stable I R) :
    (∫ v, workload I A v) - (∑ i, I.p i^2)/2 =
      ∑ i, ∫ v, waitWork I R A i v := by
  unfold workload
  rw [integral_finsetSum _ (fun i _ => a.feasible.residual_int i)]
  simp only [fun i => (a.wait_weight hr hs i).2,sum_sub_distrib,div_eq_mul_inv,sum_mul]

end OFT
