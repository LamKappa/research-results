module

public import OFT.Three

/-! Insert Z after any promised service of the old pair. Their
releases are not translated. The inserted job can be deferred. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Finset

abbrev Triple := Bool ⊕ Unit

def plus (f : Bool → ℝ) (x : ℝ) : Triple → ℝ := Sum.elim f fun _ => x

variable {R P : Bool → ℝ} {B : Run Bool} {τ t w : ℝ}

def pause (B : Run Bool) (t w : ℝ) : Run Triple where
  y := Sum.elim (fun i v => B.y i (v-piece t w v)) (fun _ => piece t w)
  C := Sum.elim (fun i => B.C i + if t < B.C i then w else 0) (fun _ => t+w)

theorem pause_feasible (a : Feasible R P B) (hτ : 0 ≤ τ) (ht : τ ≤ t) (hw : 0 < w) :
    Feasible (plus R τ) (plus P w) (pause B t w) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact a.release _
    · exact hτ
  · rintro (i|i)
    · exact a.size _
    · exact hw
  · rintro (i|i) v hv
    · exact a.start i _ ((sub_le_self _ (piece.nn hw.le)).trans hv)
    · exact piece.start hw.le ((show v ≤ τ from hv).trans ht)
  · rintro (i|i) v u hu
    · exact a.mono i (show v-piece t w v ≤ u-piece t w u by linarith [piece.speed t w hu])
    · exact piece.mono _ _ hu
  · rintro (i|i) u
    · exact a.upper _ _
    · exact piece.le
  · intro v u hu
    have he := a.capacity _ _ (show v-piece t w v ≤ u-piece t w u by linarith [piece.speed t w hu])
    simp only [Fintype.sum_sum_type,pause,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
    linarith
  · rintro (i|i) v
    · simp only [plus,pause,Sum.elim_inl,a.hits]
      unfold piece
      rw [min_def,max_def]
      split_ifs <;> constructor <;> intro h <;> linarith
    · exact piece.hits hw

theorem pause_old {i : Bool} (ht : B.C i ≤ t) : (pause B t w).C (.inl i) ≤ t := by
  simpa [pause,ht.not_gt] using ht

theorem after_one (a : Feasible R P B) (hτ : 0 ≤ τ) (ht : τ ≤ t) (hw : 0 < w)
    (he : ∃ i, B.C i ≤ t) :
    ∃ A, Feasible (plus R τ) (plus P w) A ∧ (A.jobs (plus R τ) (t+w)).card ≤ 1 := by
  obtain ⟨k,hk⟩ := he
  refine ⟨pause B t w,pause_feasible a hτ ht hw,card_le_one.mpr ?_⟩
  have h (j : Triple) (hj : j ∈ (pause B t w).jobs (plus R τ) (t+w)) :
      ∃ i, j = .inl i ∧ i ≠ k := by
    cases j with
    | inl i =>
      refine ⟨i,rfl,?_⟩
      rintro rfl
      exact (Run.mem_jobs.mp hj).2.not_ge
        ((pause_old hk).trans (le_add_of_nonneg_right hw.le))
    | inr i => exact False.elim ((Run.mem_jobs.mp hj).2.ne rfl)
  intro i hi j hj
  obtain ⟨i,rfl,hi'⟩ := h i hi
  obtain ⟨j,rfl,hj'⟩ := h j hj
  cases k <;> cases i <;> cases j <;> simp_all

theorem after_both (a : Feasible R P B) (hτ : 0 ≤ τ) (ht : τ ≤ t) (hw : 0 < w)
    (he : ∀ i, B.C i ≤ t) :
    ∃ A, Feasible (plus R τ) (plus P w) A ∧ (A.jobs (plus R τ) t).card ≤ 1 := by
  refine ⟨pause B t w,pause_feasible a hτ ht hw,card_le_one.mpr ?_⟩
  have h (j : Triple) (hj : j ∈ (pause B t w).jobs (plus R τ) t) :
      j = .inr () := by
    cases j with
    | inl i => exact False.elim ((Run.mem_jobs.mp hj).2.not_ge (pause_old (he i)))
    | inr i => rfl
  exact fun i hi j hj => (h i hi).trans (h j hj).symm

end OFT.Pair
