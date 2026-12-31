import RP.SF165.Stop.Survival

/-! Trace saturation with identity of every additional split on the
current raised live set. Retaining this information permits a direct
physical channel deletion after lifting, including zero-price edges. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {a b t u : ℚ}

def Copies (s : I → Finset V) (A : Finset V) (R T : Finset I) :=
  ∀ i ∈ T, ∃ j ∈ R, ∀ v ∈ A, v ∈ s i ↔ v ∈ s j

omit [DecidableEq I] [DecidableEq V] in
theorem Copies.same (h : Copies s A R T) (hx : x ∈ A) (hy : y ∈ A)
    (hh : Same s R x y) : Same s T x y := by
  intro e he
  obtain ⟨i,hi,hf⟩ := h _ he
  exact (hf _ hx).trans ((hh _ hi).trans (hf _ hy).symm)

omit [DecidableEq I] [DecidableEq V] in
theorem Copies.compose (h : Copies s A T H) (ha : B ⊆ A) (h' : Copies s B R T) :
    Copies s B R H := by
  intro e he
  obtain ⟨i,hi,hf⟩ := h _ he
  obtain ⟨j,hj,hf'⟩ := h' _ hi
  exact ⟨j,hj,fun v hv => (hf v (ha hv)).trans (hf' v hv)⟩

theorem saturate_with_ids (hn : Nested s E) (hD : Traces s E K A) (hr : R ⊆ E) :
    ∃ T, Saturated s E R T K A ∧ Copies s A R T := by
  let H := K.filter fun i => side s A i ∈ R.image (side s A)
  let T := R ∪ H
  have hT : T ⊆ E := union_subset hr ((filter_subset _ _).trans hD.sub)
  have hc : Copies s A R T := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact ⟨i,h,fun _ _ => Iff.rfl⟩
    obtain ⟨j,hj,he⟩ := mem_image.mp (mem_filter.mp h).2
    exact ⟨j,hj,fun _ hx => side_eq he.symm hx⟩
  refine ⟨T,⟨subset_union_left,hT,fun _ hx _ hy => hc.same hx hy,?_⟩,hc⟩
  intro B hb ha
  apply cells (hn.sub ((inter_subset_left (s₂:=K)).trans hT))
  intro x hx y hy he
  apply ha _ hx _ hy
  apply hc.same (hb hx) (hb hy)
  intro i hi
  obtain ⟨j,hj,hji⟩ := hD.covers _ (hr hi)
  have hm : j ∈ H := mem_filter.mpr ⟨hj,mem_image.mpr ⟨i,hi,hji.symm⟩⟩
  exact (side_eq hji (hb hx)).symm.trans
    ((he _ (mem_inter.mpr ⟨mem_union_right _ hm,hj⟩)).trans (side_eq hji (hb hy)))

end
end R65.Stop.Cut
