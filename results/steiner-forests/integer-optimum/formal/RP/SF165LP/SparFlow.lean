import RP.SF165LP.MatrixDefs
import RP.SF167.RealRows

/-! The quotient has one conservation equation per block and demand.
An edge is listed only at blocks at which its signed incidence is nonzero. -/
namespace R65.Journal.Spar
noncomputable section
open R67 R67.Matrix Finset
open scoped Classical

variable {X I : Type}

theorem real_both (l r : Rows X) (z : X → ℝ) :
    RealHolds (l ++ r) z ↔ RealHolds l z ∧ RealHolds r z := by
  simp only [RealHolds,List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (.inl ha),fun a ha => h a (.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

theorem real_each [QCode I] (S : Finset I) (f : I → Rows X) (z : X → ℝ) :
    RealHolds (each S f) z ↔ ∀ i ∈ S, RealHolds (f i) z := by
  simp only [RealHolds,each,List.mem_flatMap,mem_serial]
  constructor
  · exact fun h i hi r hr => h r ⟨i,hi,hr⟩
  · rintro h r ⟨i,hi,hr⟩
    exact h i hi r hr

theorem real_renamed (σ : X → X) (l : Rows X) (z : X → ℝ) :
    RealHolds (renamed σ l) z ↔ RealHolds l (z ∘ σ) := by
  simp [RealHolds,renamed,Form.real,Form.rename,Function.comp_def]

theorem rat_iff_real (l : Rows X) (z : X → ℚ) :
    holds l z ↔ RealHolds l (fun i => (z i : ℝ)) := by
  simp only [RealHolds,Form.coerce,Rat.cast_le,holds]

theorem real_sum [QCode I] (S : Finset I) (v : I → X) (c : I → ℚ) (z : X → ℝ) :
    (Form.sum S v c).real z = ∑ i ∈ S, (c i : ℝ) * z (v i) := by
  simp [Form.real,Form.sum,Function.comp_def]

variable {V E D : Type} (g : Net V E D)

def incident [Fintype E] [DecidableEq V] (W : Finset V) : Finset E :=
  univ.filter fun e => g.delta (Net.tag W) e ≠ 0

theorem real_incident [Fintype E] [DecidableEq V] [QCode E]
    (W : Finset V) (d : D) (z : Key E D → ℝ) :
    (Form.sum (incident g W) (R67.Matrix.Id.flow d) (g.delta (Net.tag W))).real z =
    (Form.sum univ (R67.Matrix.Id.flow d) (g.delta (Net.tag W))).real z := by
  rw [real_sum,real_sum]
  apply Finset.sum_subset (filter_subset _ _)
  intro e he hn
  have h0 : g.delta (Net.tag W) e = 0 := by
    by_contra h
    exact hn (mem_filter.mpr ⟨he,h⟩)
  rw [h0,Rat.cast_zero,zero_mul]

variable [Fintype V] [DecidableEq V] [DecidableEq E]

theorem at_most_two (P : Finset E) (e : E) :
    ((g.parts P).filter fun W => g.delta (Net.tag W) e ≠ 0).card ≤ 2 := by
  let S : Finset (Finset V) := {g.block P (g.ends e).1,g.block P (g.ends e).2}
  have hsub : ((g.parts P).filter fun W => g.delta (Net.tag W) e ≠ 0) ⊆ S := by
    intro W hW
    obtain ⟨hw,hn⟩ := mem_filter.mp hW
    simp only [S,mem_insert,mem_singleton]
    by_cases h1 : (g.ends e).1 ∈ W
    · exact .inl ((g.eq_of_in_part hw _).mp h1)
    by_cases h2 : (g.ends e).2 ∈ W
    · exact .inr ((g.eq_of_in_part hw _).mp h2)
    exact (hn (by simp [Net.delta,Net.tag,h1,h2])).elim
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))

variable [Fintype E]

theorem sum_incident (P : Finset E) :
    ∑ W ∈ g.parts P, (incident g W).card ≤ Fintype.card E * 2 := by
  simp only [incident,card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : E, (2 : ℕ) := by
      apply sum_le_sum
      intro e _
      rw [← card_filter]
      exact at_most_two g P e
    _ = _ := by simp

variable [QCode V] [QCode E]

def blockRows (P : Finset E) (d : D) : Rows (Key E D) :=
  each (g.parts P) fun W =>
    let b := Form.constant (g.required (Net.tag W) d)
    let q := Form.sum (incident g W) (R67.Matrix.Id.flow d) (g.delta (Net.tag W))
    [⟨b,q⟩,⟨q,b⟩]

theorem real_blocks (P : Finset E) (d : D) (z : Key E D → ℝ) :
    RealHolds (blockRows g P d) z ↔ RealHolds (conservation g P d) z := by
  rw [blockRows,conservation,real_each,real_each]
  constructor
  · intro h v _
    simpa only [RealHolds,mark_eq,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
      forall_eq,real_incident] using h _ (g.mem_parts P v)
  · intro h W hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    simpa only [RealHolds,mark_eq,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
      forall_eq,real_incident] using h v hv

variable [Fintype D] [QCode D]

def supportRows (P : Finset E) : Rows (Key E D) :=
  capacities g P ++ each univ fun d => guarded d ++ blockRows g P d

theorem real_support (P : Finset E) (z : Key E D → ℝ) :
    RealHolds (supportRows g P) z ↔ RealHolds (supports g P) z := by
  simp only [supportRows,supports,real_both,real_each,real_blocks]

end
end R65.Journal.Spar
