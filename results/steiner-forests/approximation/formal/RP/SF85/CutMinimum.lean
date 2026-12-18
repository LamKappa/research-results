import RP.SF85.Minimum
namespace R85.Solver
open Finset RationalLP R85.Matrix
noncomputable section
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E]
    [DecidableEq D] [QCode V] [QCode E] [QCode D] (g : Net V E D)

omit [QCode E] in
private theorem linear (b : E → ℚ) : Allowed univ (fun x => ∑ i, (b i:ℝ)*x i) := by
  suffices ∀ S : Finset E, Allowed univ (fun x => ∑ i ∈ S, (b i:ℝ)*x i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using (Allowed.zero (univ : Finset E))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact ((Allowed.coord _ (mem_univ i)).mul (b i)).add ih

omit [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D] [DecidableEq E]
    [QCode V] [QCode D] [QCode E] in
theorem cut_iff {x : E → ℚ} :
    g.Covers ∅ x ↔ ((∀ i, 0 ≤ (x i:ℝ)) ∧
      ∀ l : V → Bit, g.sig l ≠ 0 → 1 ≤ ∑ i, (g.cap l i:ℝ)*(x i:ℝ)) := by
  constructor
  · intro h
    refine ⟨fun i => by exact_mod_cast h.nn i,fun l hl => ?_⟩
    simpa only [Rat.cast_one,Rat.cast_sum,Rat.cast_mul] using
      (Rat.cast_le (K:=ℝ)).mpr (h.cut l (by simp [Net.closed]) hl)
  rintro ⟨hn,hc⟩
  refine ⟨fun i => by exact_mod_cast hn i,fun l _ hl => ?_⟩
  apply (Rat.cast_le (K:=ℝ)).mp
  simpa only [Rat.cast_one,Rat.cast_sum,Rat.cast_mul] using hc l hl

omit [Fintype D] [QCode V] [QCode D] [QCode E] [DecidableEq D] in
theorem cut_min (hg : g.possible) :
    ∃ x : E → ℚ, g.Covers ∅ x ∧ IsLeast (cutValues g) (g.value x:ℝ) := by
  let I := E ⊕ {l : V → Bit // g.sig l ≠ 0}
  let f (u : I) (z : E → ℝ) := match u with
    | .inl i => -z i
    | .inr l => 1-∑ i, (g.cap l.val i:ℝ)*z i
  let v (z : E → ℝ) := ∑ i, (g.cost i:ℝ)*z i
  have ha : ∀ j, Allowed univ (f j) := by
    rintro (i|l)
    · exact (Allowed.coord _ (mem_univ i)).neg
    · simpa only [Rat.cast_one] using (Allowed.flat (A:=univ) 1).sub (linear (g.cap l.val))
  have he (z : E → ℝ) : (∀ j, f j z ≤ 0) ↔
      ((∀ i, 0 ≤ z i) ∧ ∀ l : V → Bit, g.sig l ≠ 0 → 1 ≤ ∑ i, (g.cap l i:ℝ)*z i) := by
    constructor
    · exact fun h => ⟨fun i => neg_nonpos.mp (h (.inl i)),
        fun l hl => sub_nonpos.mp (h (.inr ⟨l,hl⟩))⟩
    rintro ⟨hn,hc⟩ (i|l)
    · exact neg_nonpos.mpr (hn i)
    · exact sub_nonpos.mpr (hc _ l.property)
  have hh (z : E → ℝ) (hz : ∀ j, f j z ≤ 0) : 0 ≤ v z :=
    sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast g.nn i) (((he z).mp hz).1 i)
  have h0 : g.completes ∅ univ := by simpa [Net.completes,Net.possible] using hg
  have h1 := (cut_iff g).mp (g.covers_true h0)
  obtain ⟨x,hx,ht⟩ := least f ha (linear g.cost) hh ⟨_,(he _).mpr h1⟩
  have hc := (he _).mp hx
  have hv : v (fun i => x i) = (g.value x:ℝ) := by
    simp only [v,Net.value,Rat.cast_sum,Rat.cast_mul]
  refine ⟨x,(cut_iff g).mpr hc,⟨_,hc.1,hc.2,hv⟩,?_⟩
  rintro _ ⟨z,hn,hj,rfl⟩
  rw [← hv]
  exact ht _ ((he _).mpr ⟨hn,hj⟩)

end
end R85.Solver

