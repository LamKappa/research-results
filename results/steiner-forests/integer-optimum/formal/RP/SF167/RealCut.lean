import RP.SF167.RealRows
import RP.SF167.Run
namespace R67.Solver
open Finset
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E]
    [DecidableEq D] [QCode V] [QCode E] [QCode D] (g : Net V E D)
    {P F : Finset E} {es : List E} {x : E → ℚ}
open R67.Matrix
noncomputable section
open scoped Classical


def cutValues : Set ℝ :=
  {c | ∃ z : E → ℝ, (∀ i, 0 ≤ z i) ∧
     (∀ l : V → Bit, g.sig l ≠ 0 → 1 ≤ ∑ i, (g.cap l i:ℝ)*z i) ∧
     (∑ i, (g.cost i:ℝ)*z i)=c}

omit [QCode V] [QCode E] [QCode D] [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] [DecidableEq E] in
theorem nonnegative : BddBelow (cutValues g) := by
  refine ⟨0,?_⟩
  rintro _ ⟨z,hz,_,rfl⟩
  exact sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast g.nn i) (hz i)

omit [QCode V] [QCode E] [QCode D] [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] [DecidableEq E] in
theorem between {z : E → ℚ} (h : g.Covers ∅ z) :
    sInf (cutValues g) ≤ (g.value z:ℝ) := by
  apply csInf_le (nonnegative g)
  refine ⟨fun i => z i,fun i => by simpa using (Rat.cast_le (K:=ℝ)).mpr (h.nn i),?_,?_⟩
  · intro l hl
    simpa only [Rat.cast_one,Rat.cast_sum,Rat.cast_mul] using
      (Rat.cast_le (K:=ℝ)).mpr (h.cut l (by simp [Net.closed]) hl)
  unfold Net.value
  simp only [Rat.cast_sum,Rat.cast_mul]

theorem below {c : ℚ} (hc : c ∈ ValuesOf (program g)) : sInf (cutValues g) ≤ c := by
  have hr {w : ℚ} (h : w ∈ ValuesOf (initialRows g)) : sInf (cutValues g) ≤ w := by
    obtain ⟨z,hz,rfl⟩ := h
    obtain ⟨_,r,hsub,hw⟩ := (initial_iff g (original z)).mp ⟨z,rfl,hz⟩
    obtain ⟨y,hy,he⟩ := g.free_lift (g.flow_cut hw)
    have ht : (initialRows g).minimize.eval z=g.value (original z) := total_eq g _ _
    rw [ht]
    exact (between _ hy).trans (Rat.cast_le.mpr (he.trans_le (LP.monotone hsub)))
  unfold program at hc
  split at hc
  · split at hc
    · exact hr hc
    rw [written_eq] at hc
    obtain ⟨z,hz,he⟩ := hc
    obtain ⟨s,⟨w,h1,h2⟩,h3⟩ := LP.cut_to_root hz
    exact (between _ h1).trans (Rat.cast_le.mpr (h2.trans_le (h3.trans_eq he)))
  exact hr hc

theorem exact_gap (hg : g.possible) :
    ∃ H, solve g=some H ∧ g.serves H ∧ g.forest H ∧
      sInf (cutValues g) ≤ sInf (realCosts (program g)) ∧
      sInf (realCosts (program g)) ≤ (g.opt ∅:ℝ) ∧ g.opt ∅ ≤ g.bill H ∧
      (g.bill H:ℝ) ≤ (33567/20000) * sInf (realCosts (program g)) := by
  obtain ⟨H,he,hf,ht,hlo,hp⟩ := guarantee g hg
  have h0 := real_insert (feasible_opt g hg)
  have hne : (realCosts (program g)).Nonempty := ⟨_,h0⟩
  have h1 : sInf (cutValues g) ∈ lowerBounds (realCosts (program g)) := by
    intro c hc
    obtain ⟨q,hq,hqc⟩ := real_reduce hc
    exact (below _ hq).trans hqc
  refine ⟨H,he,hf,ht,le_csInf hne h1,csInf_le ⟨_,h1⟩ h0,hlo,?_⟩
  apply (div_le_iff₀' (by norm_num : (0:ℝ) < 33567/20000)).mp
  apply le_csInf hne
  intro c hc
  obtain ⟨q,hq,hqc⟩ := real_reduce hc
  refine le_trans ?_ hqc
  apply (div_le_iff₀' (by norm_num : (0:ℝ) < 33567/20000)).mpr
  simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] using
    (Rat.cast_le (K:=ℝ)).mpr (hp q hq)
end
end R67.Solver
