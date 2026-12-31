import RP.SF165.Rate.Graph.Revenue

/-! All public inner rows can be announced together, including sums
of designated rows. Only the original generating family must be
represented by physical rim labels. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {V X E D : Type} [DecidableEq X] [DecidableEq D] [Fintype D] [DecidableEq E]
  {F A P : Finset E} {s : E → Mask D} {R : Finset D} {r : E}
  {G : Ends X ↥A} {h : ↥A} {g : Net V E D} {I B S : Finset (Mask D)}
  {W : Submodule Bit (Mask D)}

def inner (R : Finset D) (W : Submodule Bit (Mask D)) (I : Finset (Mask D)) :=
  I.filter (fun i => clip R i ∈ W)

omit [Fintype D] in
@[simp] theorem mem_inner {i : Mask D} : i ∈ inner R W I ↔ i ∈ I ∧ clip R i ∈ W :=
  mem_filter

omit [Fintype D] in
theorem inner_sub (R : Finset D) (W : Submodule Bit (Mask D)) (I : Finset (Mask D)) :
    inner R W I ⊆ I := filter_subset _ _

omit [Fintype D] in
theorem inner_le (R : Finset D) (W : Submodule Bit (Mask D)) (I : Finset (Mask D)) :
    baseSpace R (inner R W I) ≤ W := rows_le.mpr fun _ hi => (mem_inner.mp hi).2

omit [Fintype D] in
theorem inner_eq (R : Finset D) (hs : B ⊆ I) :
    baseSpace R (inner R (baseSpace R B) I) = baseSpace R B := by
  refine le_antisymm (inner_le ..) (rows_mono (clip R) ?_)
  exact fun _ hi => mem_inner.mpr ⟨hs hi,row_mem (clip R) hi⟩

theorem View.extended (a : View F s R r A G h) (hr : g.Routing P F s)
    (hw : Protected (labels R s A) h W)
    (hh : W ≤ baseSpace R (inner R W I))
    (hq : faithful (clip R) (rows id I)) (hs : S ⊆ I)
    {T : Finset ↥A} (ht : Indep (whole (labels R s A) h) (labels R s A) T)
    (hm : rows (clip R) S ≤ rows (labels R s A) T ⊔ W) :
    ∃ q,Duplex g P F s R A h W (inner R W I ∪ S) ∅ q := by
  have hc : inner R W I ∪ S ⊆ I := union_subset (inner_sub ..) hs
  refine a.duplex hr (hq.sub (rows_mono id hc)) hw
    (hh.trans (rows_mono _ subset_union_left)) ?_
  intro l hl
  refine ⟨reserved (labels R s A) h W l,le_rfl,by simp only [rows_empty,bot_le],?_⟩
  apply (clear_extended a.code hw hl ht).sub
  unfold baseSpace
  rw [rows_union]
  exact sup_le ((inner_le ..).trans le_sup_right) hm

def demand (R : Finset D) (W : Submodule Bit (Mask D))
    (I : Finset (Mask D)) (m : Mask D → ℕ) :=
  (I \ inner R W I).filter (fun i => 0 < m (clip R i))

theorem demand_eq (R : Finset D) (W : Submodule Bit (Mask D))
    (I : Finset (Mask D)) (m : Mask D → ℕ) (fee : Mask D → ℚ) :
    (∑ i ∈ I \ inner R W I,(m (clip R i):ℚ)/4 * fee i)*4 =
      ∑ i ∈ demand R W I m,fee i*m (clip R i) := by
  rw [sum_mul,demand,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases ht : 0 < m (clip R i)
  · rw [ite_eq_left ht];ring
  simp [Nat.eq_zero_of_not_pos ht]

theorem View.collect_inner (a : View F s R r A G h) (hr : g.Routing P F s)
    (hw : Protected (labels R s A) h W)
    (hh : W ≤ baseSpace R (inner R W I))
    (hq : faithful (clip R) (rows id I)) {m : Mask D → ℕ} {fee : Mask D → ℚ}
    (ha : Claimable (labels R s A) (whole (labels R s A) h) W
      (demand R W I m) (clip R) fee (m ∘ clip R)) :
    ∃ S ⊆ I,∃ q,Duplex g P F s R A h W S ∅ q ∧
      (∑ i ∈ inner R W I,fee i)+(∑ i ∈ I \ inner R W I,(m (clip R i):ℚ)/4*fee i) ≤
      ∑ i ∈ S,fee i := by
  obtain ⟨U,hu,T,ht,hm,hp⟩ := ha
  have hs : U ⊆ I \ inner R W I := hu.trans (filter_subset ..)
  have h₀ : U ⊆ I := hs.trans sdiff_subset
  have hd : Disjoint (inner R W I) U :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hs h₂)).2 h₁
  obtain ⟨q,hq'⟩ := a.extended hr hw hh hq h₀ ht hm
  refine ⟨_,union_subset (inner_sub ..) h₀,q,hq',?_⟩
  rw [sum_union hd]
  apply add_le_add le_rfl
  simp only [Function.comp_apply] at hp
  rw [← demand_eq] at hp
  linarith only [hp]

end
end R65.Rate.Graph
