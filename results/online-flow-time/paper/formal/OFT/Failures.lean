module

public import OFT.Information

/-! A first-difference argument needing no eventual completion.
A missing hit is encoded as zero and never enters the positive event set. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {A B : Run ι} {r p q : ι → ℝ} {slot : Bool}

theorem Attempt.positive_hit (a : Attempt slot r p A) (hr : ∀ i, 0 ≤ r i)
    (hp : ∀ i, 0 < p i) (i : ι) (t : ℝ) :
    A.y i t = p i ↔ 0 < A.C i ∧ A.C i ≤ t := by
  rcases a.hit i with ⟨h,h'⟩|h
  · exact iff_of_false (h' t).ne (fun e => e.1.ne h.symm)
  have he : 0 < A.C i := by
    by_contra! hn
    have hh := (h 0).mpr hn
    rw [a.service.start i _ (hr i)] at hh
    exact (hp i).ne hh
  rw [h t,and_iff_right he]

/-- Equal reports strictly before a given time determine cumulative
service, even for a policy that may never complete its jobs. -/
theorem no_difference (a : Attempt slot r p A) (b : Attempt slot r q B)
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (online : ∀ u, Reports A B u → ∀ i, A.y i u = B.y i u) (t : ℝ)
    (spare : ∀ i, p i ≠ q i → A.y i t < p i ∧ A.y i t < q i) :
    ∀ i, A.y i t = B.y i t := by
  apply online t
  by_contra he
  unfold Reports at he
  push Not at he
  obtain ⟨i,hi,hd⟩ := he
  let E := (univ.image A.C ∪ univ.image B.C).filter (fun v =>
    0 < v ∧ ∃ j, A.C j ≠ B.C j ∧ (A.C j = v ∨ B.C j = v))
  have left (j : ι) (hj : A.C j ≠ B.C j) (hs : 0 < A.C j) : A.C j ∈ E :=
    mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
      hs,j,hj,Or.inl rfl⟩
  have right (j : ι) (hj : A.C j ≠ B.C j) (hs : 0 < B.C j) : B.C j ∈ E :=
    mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ _)),
      hs,j,hj,Or.inr rfl⟩
  obtain ⟨v,hv,hvt⟩ : ∃ v ∈ E, v < t := hi.elim
    (fun h => ⟨_,left i hd h.1,h.2⟩) (fun h => ⟨_,right i hd h.1,h.2⟩)
  let u := E.min' ⟨v,hv⟩
  have hu : u ∈ E := min'_mem _ _
  have hm (x : ℝ) (hx : x ∈ E) : u ≤ x := E.min'_le _ hx
  have hut := (hm _ hv).trans hvt.le
  have same : Reports A B u := by
    intro j hj
    by_contra h
    exact hj.elim (fun e => e.2.not_ge (hm _ (left j h e.1)))
      (fun e => e.2.not_ge (hm _ (right j h e.1)))
  obtain ⟨h0,j,hj,hh⟩ := (mem_filter.mp hu).2
  have hserv := online _ same j
  have hle := a.service.mono j hut
  have ha := a.positive_hit hr hp j u
  have hb := b.positive_hit hr hq j u
  rcases hh with h|h
  · have e := ha.mpr ⟨h0.trans_eq h.symm,h.le⟩
    have he : p j = q j := by_contra fun h' => (spare _ h').1.not_ge (e.ge.trans hle)
    have hy := hb.mp (hserv.symm.trans (e.trans he))
    exact hj (h.trans ((hm _ (right j hj hy.1)).antisymm hy.2))
  · have e := hserv.trans (hb.mpr ⟨h0.trans_eq h.symm,h.le⟩)
    have he : p j = q j := by_contra fun h' => (spare _ h').2.not_ge (e.ge.trans hle)
    have hy := ha.mp (e.trans he.symm)
    exact hj ((hy.2.antisymm (hm _ (left j hj hy.1))).trans h.symm)

end OFT
