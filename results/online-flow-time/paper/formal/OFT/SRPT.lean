module

public import OFT.Nearest

/-! Construct the offline SRPT comparator using all true sizes, and
identify its flow cost with the infimum over feasible runs. This is
the only place where a true size is given to the dispatch rule. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

variable {ι : Type} [Fintype ι] {I : Instance ι} {s : State ι}
  {A B : Run ι} {r p : ι → ℝ}

def Instance.known (I : Instance ι) : Instance ι :=
  ⟨I.r,fun i => [I.p i],I.rn,fun i => by simp [Positive,I.pp],fun _ => by simp⟩

omit [Fintype ι] in
@[simp] theorem Instance.known_p (I : Instance ι) : I.known.p = I.p := by
  funext i;change [I.p i].sum = I.p i;simp

omit [Fintype ι] in
@[simp] theorem Instance.known_r (I : Instance ι) : I.known.r = I.r := rfl

omit [Fintype ι] in
theorem Instance.known_grid (I : Instance ι) (hg : ∀ i, NatTime (I.r i) ∧ NatTime (I.p i)) :
    I.known.Grid := by
  intro i
  refine ⟨(hg _).1,?_⟩
  intro x hx
  change x ∈ [I.p i] at hx
  rw [List.mem_singleton.mp hx]
  exact (hg _).2

omit [Fintype ι] in
theorem Instance.Grid.rp (hg : I.Grid) (i : ι) : NatTime (I.r i) ∧ NatTime (I.p i) :=
  ⟨(hg _).1,Integral.sum (hg _).2⟩

theorem known_live (I : Instance ι) (s : State ι) : I.known.live s = alive I.r I.p s := by
  ext i;simp

theorem known_end (h : I.known.OK s) {i : ι} (hi : i ∈ I.known.live s) :
    ((I.known.board s).op i).stop = I.p i := by
  have hx := (Instance.mem_live.mp hi).2
  rw [Instance.known_p] at hx
  have he : Cursor.Fits ⟨[],I.p i⟩ (I.known.g i) (s.x i) :=
    ⟨⟨[],by simp [Cursor.seen,Instance.known]⟩,by simpa using h.nn i,by simpa using hx⟩
  rw [(h.fit hi).unique (I.known.pos i) he]
  simp

theorem known_step {a : Option ι} {u : ℝ}
    (e : I.known.Step s a u) (hr : nearest (I.known.board s) = a) :
    ShortStep I.r I.p s (s.next a u) := by
  refine ⟨e.lt.le,e.releases,e.next_ok.start,by simpa using e.ok.le,
    fun i => le_add_of_nonneg_right (inc_nn _ _ (sub_nonneg.mpr e.lt.le)),?_⟩
  rw [←known_live]
  cases a with
  | none => exact Or.inl (e.idle rfl)
  | some i =>
    refine Or.inr ⟨i,⟨?_,?_⟩,by simp [State.next]⟩
    · rw [←known_live];exact e.active rfl
    intro j hj
    rw [←known_live] at hj
    have h := nearest_min hr hj
    rw [known_end e.ok (e.active rfl),known_end e.ok hj] at h
    exact h

theorem known_dominance (h : Reach I.known nearest s) (b : Feasible I.r I.p B) :
    Dominates I.r I.p B.y s := by
  induction h with
  | init => exact dominates_zero b.partialService I.rn
  | more _ e he ih => exact (known_step e he).next b.partialService ih

def srpt (I : Instance ι) := closeRun I.known

theorem srpt_feasible (I : Instance ι) : Feasible I.r I.p (srpt I) := by
  simpa only [srpt,Instance.known_r,Instance.known_p] using (close_exec I.known).feasible

theorem srpt_grid (I : Instance ι) (hg : ∀ i, NatTime (I.r i) ∧ NatTime (I.p i)) :
    (srpt I).Slots := (srpt_feasible I).slots ((close_exec I.known).grid (I.known_grid hg))

theorem jobs_alive (ha : Feasible r p A) (t : ℝ) :
    A.jobs r t = alive r p (atTime A.y t) := by
  ext i;simp [atTime,live_eq ha]

theorem srpt_point (I : Instance ι) (b : Feasible I.r I.p B) (t : ℝ) :
    (srpt I).queue I.r t ≤ B.queue I.r t := by
  rcases lt_or_ge t 0 with h|h
  · have he : (srpt I).jobs I.r t = ∅ := eq_empty_of_forall_notMem fun i hi =>
      h.not_ge ((I.rn i).trans (Run.mem_jobs.mp hi).1)
    rw [Run.queue,he,card_empty,Nat.cast_zero];exact B.queue_nonneg _ _
  have hs := srpt_feasible I
  have hd := known_dominance ((close_exec I.known).reach t h) b
  have he := hd.count (fun i => hs.upper i t) b.partialService
  rw [Run.queue,Run.queue,jobs_alive hs,jobs_alive b]
  exact Nat.cast_le.mpr he

theorem srpt_optimal (I : Instance ι) (b : Feasible I.r I.p B) :
    (srpt I).flow I.r ≤ B.flow I.r := by
  rw [(srpt_feasible I).flow_eq,b.flow_eq]
  exact MeasureTheory.integral_mono ((srpt I).queue_integrable _) (B.queue_integrable _)
    (srpt_point I b)

def opt (r p : ι → ℝ) : ℝ := sInf {x : ℝ | ∃ B, Feasible r p B ∧ B.flow r = x}

theorem opt_eq (I : Instance ι) : opt I.r I.p = (srpt I).flow I.r := by
  exact IsLeast.csInf_eq ⟨⟨_,srpt_feasible I,rfl⟩,by
    rintro _ ⟨B,h,rfl⟩
    exact srpt_optimal I h⟩

theorem opt_le (b : Feasible r p B) : opt r p ≤ B.flow r := by
  refine csInf_le ⟨0,?_⟩ ⟨_,b,rfl⟩
  rintro _ ⟨A,h,rfl⟩;exact h.cost_nn

theorem opt_pos [Nonempty ι] (I : Instance ι) : 0 < opt I.r I.p := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := srpt_feasible I
  rw [opt_eq]
  exact (I.pp i).trans_le ((h.cost_lb i).trans (single_le_sum
    (f:=fun j => (srpt I).C j-I.r j) (fun j _ => sub_nonneg.mpr (h.finish_gt j).le) (mem_univ i)))

end OFT
