module

public import OFT.ServiceArea
public import OFT.Causality

/-! The service integrals belong to the executed schedule. The
deterministic trajectory is unique, so a measured construction may
be used even if the run was obtained by a different existence proof. -/
@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory Set
open scoped Classical
variable {ι : Type} [Fintype ι] {I : Instance ι} {R : Rule ι}
  {s : State ι} {y : ι → ℝ → ℝ} {A : Run ι}

theorem measured_path {s : State ι} {y : ι → ℝ → ℝ} (hr : R.Sound) (hs : Stable I R) (h : History I R s y)
    (m : Measured I R s y) : ∃ s y, History I R s y ∧ I.Done s ∧ Measured I R s y := by
  by_cases hd : I.Done s
  · exact ⟨s,y,h,hd,m⟩
  obtain ⟨u,e,he⟩ := Instance.next_event h.reached.ok hr hd
  exact measured_path hr hs (h.more e he rfl) (m.more h e rfl hs)
termination_by I.fuel s
decreasing_by exact e.decrease he

theorem Executes.unique_y {B : Run ι} (a : Executes I R A) (b : Executes I R B)
    (hs : Stable I R) : A.y = B.y := by
  funext i t
  apply same_service a b hs hs _ i
  intro v _ _ hv
  have he : atTime A.y v = atTime B.y v := atTime_eq hv rfl
  rw [he]

theorem Executes.act_areas (a : Executes I R A) (hr : R.Sound) (hs : Stable I R) (i : ι) :
    (Integrable (working I R A.y i) volume ∧ (∫ v, working I R A.y i v) = I.p i) ∧
    (Integrable (servedWork I R A.y i) volume ∧ (∫ v, servedWork I R A.y i v) = (I.p i)^2/2) := by
  obtain ⟨s,y,h,hd,m⟩ := measured_path hr hs (history_start I R) (measured_start I R)
  obtain ⟨B,b,hB⟩ := h.run hr hd
  have he := (a.unique_y b hs).trans hB
  rw [←he] at h m
  have hz (v : ℝ) (hv : v ∉ Ico 0 s.t) : working I R A.y i v = 0 := by
    have hn : R (I.board (atTime A.y v)) ≠ some i := by
      intro e
      have hh := Instance.mem_live.mp ((hr _).2 _ e)
      have hx := (I.rn _).trans hh.1
      have ht : s.t ≤ v := le_of_not_gt fun ht => hv ⟨hx,ht⟩
      exact hh.2.ne ((h.frozen _ _ ht).trans (hd _))
    rw [working,ite_eq_right hn]
  have hw := (m.work i).global (fun v hv => by rw [servedWork,hz v hv,zero_mul])
  exact ⟨by simpa [hd i] using (m.time i).global hz,by simpa [hd i,spent] using hw⟩

end OFT
