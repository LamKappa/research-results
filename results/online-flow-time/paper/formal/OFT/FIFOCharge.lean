module

public import OFT.FIFO
public import OFT.Lists

/-! FIFO's waiting jobs are unstarted. For any interval of sizes
[a,b], charge total waiting relative to SRPT, then restore service. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset MeasureTheory
open scoped Classical ENNReal
variable {ι : Type} [Fintype ι] {I : Instance ι} {R : Rule ι}
  {f : ι ↪ ℕ} {A B : Run ι} {a b : ℝ}

theorem fifo_lower (ha : Executes I (pull fifo f) A) (hl : ∀ i, a ≤ I.p i) :
    a*(A.flow I.r - ∑ i, I.p i) ≤ ∑ i, ∫ v, waitWork I (pull fifo f) A i v := by
  rw [Run.flow,←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have ht := ha.wait_time (pull_sound fifo_sound f) (fifo_stable I f) i
  have hw := ha.wait_weight (pull_sound fifo_sound f) (fifo_stable I f) i
  rw [←ht.2,←integral_const_mul]
  refine integral_mono (ht.1.const_mul a) hw.1 ?_
  intro v
  simp only [ha.feasible.wait_work,ha.feasible.wait_bit (pull_sound fifo_sound f)]
  by_cases h : i ∈ A.jobs I.r v ∧ pull fifo f (I.board (atTime A.y v)) ≠ some i
  · rw [bit_yes h,mul_one,one_mul,fifo_unstarted ha h.1 h.2,sub_zero]
    exact hl i
  · rw [bit_no h,mul_zero,zero_mul]

theorem waits_upper (ha : Executes I R A) (hr : R.Sound) (hs : Stable I R)
    (hu : ∀ i, I.p i ≤ b) :
    (∑ i, ∫ v, waitWork I R A i v) ≤ b*(A.flow I.r - ∑ i, I.p i) := by
  rw [Run.flow,←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have ht := ha.wait_time hr hs i
  have hw := ha.wait_weight hr hs i
  rw [←ht.2,←integral_const_mul]
  refine integral_mono hw.1 (ht.1.const_mul b) ?_
  intro v
  simp only [ha.feasible.wait_work,ha.feasible.wait_bit hr]
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_self _ (ha.feasible.nn _ _)).trans (hu i)) (bit_nonneg _)

theorem fifo_bound (I : Instance ι) (f : ι ↪ ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hl : ∀ i, a ≤ I.p i) (hu : ∀ i, I.p i ≤ b) :
    (fifoRun I f).flow I.r ≤ (b/a)*opt I.r I.p := by
  have hs := fifo_exec I f
  have ht := close_exec I.known
  have hw := fifo_lower hs hl
  have hv := waits_upper ht nearest_sound (nearest_stable _)
    (show ∀ i, I.known.p i ≤ b by rw [Instance.known_p];exact hu)
  rw [←waiting_identity hs (pull_sound fifo_sound f) (fifo_stable I f)] at hw
  rw [←waiting_identity ht nearest_sound (nearest_stable _)] at hv
  rw [workload_same hs ht rfl I.known_p.symm] at hw
  rw [I.known_p,Instance.known_r] at hv
  have he : 0 ≤ ∑ i, I.p i := sum_nonneg fun i _ => (I.pp i).le
  rw [opt_eq,div_mul_eq_mul_div,le_div_iff₀ ha]
  unfold srpt
  linarith only [hw,hv,mul_le_mul_of_nonneg_right hab he]

def fifoPolicy : Policy := ⟨fun I => fifoRun I.toInstance I.name⟩

theorem fifo_admissible {slot early : Bool} (F : MenuClass) :
    Admissible (lists slot early F) fifoPolicy := by
  constructor
  · intro ι ft I hi
    exact ((fifo_exec I.toInstance I.name).legal (slot:=slot) hi.1.grid).attempt
  · intro ι κ ft ft' I J hi hj t h
    have ea := fifo_exec I.toInstance I.name
    have eb := fifo_exec J.toInstance J.name
    exact uniform fifo_sound ea eb (fifo_stable _ _) (fifo_stable _ _)
      (Aligned.list_boards (early:=early) (slot:=slot) h ea.feasible eb.feasible hi.1 hj.1)

theorem fifo_ratio {slot early : Bool} {F : MenuClass} (ha : 0 < a) (hab : a ≤ b)
    (bounds : ∀ {ι : Type} (M : Menu ι), M.Valid slot → F M → ∀ i z,
      Entry (M.g i) z → a ≤ z ∧ z ≤ b) :
    detCR (lists slot early F) ≤ ENNReal.ofReal (b/a) := by
  have hb := ha.trans_le hab
  refine (det_le (fifo_admissible F)).trans (worst_le (by positivity) ?_)
  intro ι ft I hi
  have hh (i : ι) := bounds I.plan hi.1.1 hi.2 i _ (hi.1.has i)
  exact ⟨(fifo_exec I.toInstance I.name).feasible,
    fifo_bound I.toInstance I.name ha hab (fun i => (hh i).1) (fun i => (hh i).2)⟩

end OFT
