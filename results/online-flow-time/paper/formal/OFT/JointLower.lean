module

public import OFT.Lower

/-! T1, lower direction. Even against continuous time sharing the
hard public plan and the comparison can be made integral. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

def Menu.Bounded {ι : Type} (I : Menu ι) (m : ℕ) (μ : ℝ) :=
  ∀ i, ∃ t : Table m μ, I.g i = t.gaps

theorem term_of_last {g u : Gaps} {d : ℝ} (he : g = u ++ [d]) (hu : 0 < MaxGap u) :
    LTerm g (lastRatio u d) := by
  have hn : u ≠ [] := by intro e;simp [e] at hu
  exact Or.inr ⟨u,d,[],hn,by simpa using he,rfl⟩

/-- Unit slots, *every real span cap*, and a plan announced at time zero.
The result quantifies over all tape laws after the common list is fixed. -/
theorem joint_lower {m : ℕ} {μ C : ℝ} (hm : 1 ≤ m) (hμ : 1 ≤ μ)
    (hc : C < min (m:ℝ) μ) (slot : Bool) :
    ∃ t : Table m μ, Integral t.gaps ∧ ∃ ι : Type, ∃ _ : Fintype ι, ∃ I : Menu ι,
      I.Valid slot ∧ I.Bounded m μ ∧ I.Common t.gaps ∧ I.Hard slot C := by
  have he : ∃ t : Table m μ, Integral t.gaps ∧ ∃ L, LTerm t.gaps L ∧ C < L := by
    rcases lt_or_ge C 1 with h|h
    · let t : Table m μ := ⟨1,[],by simp [Positive],hm,by simpa using hμ⟩
      exact ⟨t,by simp [Integral,Table.gaps,t];exact ⟨1,by simp⟩,1,Or.inl rfl,h⟩
    · have hm' : 2 ≤ m := by
        have h' : (1:ℝ) < m := h.trans_lt (lt_min_iff.mp hc).1
        exact_mod_cast h'
      obtain ⟨t,u,d,e,_,hi,hu,hh⟩ := integerWitness hm' (h.trans_lt (lt_min_iff.mp hc).2) hc
      exact ⟨t,hi,_,term_of_last e hu,hh⟩
  obtain ⟨t,hi,L,hl,h⟩ := he
  obtain ⟨ι,ft,I,hv,hcom,hd⟩ := common_lower (slot:=slot) t.positive (List.cons_ne_nil _ _)
    (fun _ => hi) hl h
  exact ⟨t,hi,ι,ft,I,hv,fun i => ⟨t,hcom i⟩,hcom,hd⟩

/-- Continuous time permits one fixed table using the whole allowed
span, with all m entries, for every proposed smaller constant. -/
theorem full_span_lower {m : ℕ} {μ : ℝ} (hm : 2 ≤ m) (hμ : 1 < μ) :
    ∃ t : Table m μ, t.gaps.length = m ∧ t.first = 1 ∧ t.gaps.sum = μ ∧
    ∀ C : ℝ, C < min (m:ℝ) μ → ∃ ι : Type, ∃ _ : Fintype ι, ∃ I : Menu ι,
      I.Valid false ∧ I.Common t.gaps ∧ I.Hard false C := by
  obtain ⟨t,u,d,e,hn,hf,hs,hu,hl⟩ := fullSpan hm hμ
  refine ⟨t,hn,hf,hs,?_⟩
  intro C h
  rw [← hl] at h
  exact common_lower t.positive (List.cons_ne_nil _ _) (by simp) (term_of_last e hu) h

end OFT
