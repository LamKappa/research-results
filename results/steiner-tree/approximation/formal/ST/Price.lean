import ST.Prune
/-! The threshold is subtracted before the representatives are chosen.
No positivity is required of a terminal link's adjusted price. -/
namespace ST
open KSum Physical Normalize
variable {V E : Type} [DecidableEq V] [DecidableEq E]

noncomputable def shifted {α : Type} (w : α → ℝ) (fee : ℝ) (j : α) :=
  max (w j - fee) 0

theorem lower_total {α : Type} (w : α → ℝ) (fee : ℝ) (S : Finset α) :
    (∑ j ∈ S, w j) - S.card * fee ≤ ∑ j ∈ S, shifted w fee j := by
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ _ => le_max_left .. 

theorem floor_gap {α : Type} (S : Finset α) (p : α → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ S, 0 < p j → δ ≤ p j := by
  classical
  by_cases hn : (S.filter (fun j => 0 < p j)).Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_min_image _ p hn
    exact ⟨_,(Finset.mem_filter.mp hi).2,fun j hj h => hm j (Finset.mem_filter.mpr ⟨hj,h⟩)⟩
  · exact ⟨1,zero_lt_one,fun j hj h => (hn ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩⟩).elim⟩

variable {T S₀ K R : Finset V} {S : Finset (V × V)} {p : V × V → ℝ} {δ : ℝ}

theorem reps_image (rep : Representatives (pairs V) (light S p δ) K R)
    {t : ℝ} (ht : δ ≤ t) :
    K.image (cut S p t) = R.image (cut S p t) := by
  refine Finset.Subset.antisymm ?_ (Finset.image_mono _ rep.subset)
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨u,hu,h⟩ := rep.covers v hv
  have sub : light S p δ ⊆ light S p t := by
    intro j hj
    obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hs,hl.trans_le ht⟩
  exact Finset.mem_image.mpr ⟨u,hu, ((cut_induces S p t v u).mpr (reach_mono _ sub h)).symm⟩

theorem reps_charge (rep : Representatives (pairs V) (light S p δ) K R)
    (gap : ∀ j ∈ S, 0 < p j → δ ≤ p j) (pos : ∀ j ∈ S, 0 ≤ p j) :
    charge T 1 (S.image p) (cut S p) (width (S.image p)) K =
    charge T 1 (S.image p) (cut S p) (width (S.image p)) R := by
  refine Finset.sum_congr rfl ?_
  intro t ht
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
  rcases (pos j hj).eq_or_lt with he | gt
  · have empty : ((S.image p).filter (· < p j)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hy,hlt⟩ := Finset.mem_filter.mp hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (hlt.trans_eq he.symm).not_ge (pos _ hx)
    have hz : width (S.image p) (p j) = 0 := by
      rw [width,lower,dite_eq_right (by simp [empty]),← he,sub_zero]
    rw [hz,zero_mul,zero_mul]
  · simp only [contribution,parts,reps_image rep (gap j hj gt)]

theorem rep_inj (rep : Representatives (pairs V) (light S p δ) K R)
    {U : Finset V} (sub : U ⊆ R) :
    parts U (cut S p δ) = U.card :=
  Finset.card_image_of_injOn fun x hx y hy e =>
    rep.separate x (sub hx) y (sub hy) ((cut_induces _ _ _ _ _).mp e)

/-- For every tree A on a set of representatives, the complete insertion
is legal and every removed edge has strictly positive shifted price. -/
theorem insert_reps {U : Finset V} (ut : U ⊆ T) (un : U.Nonempty)
    (hf : Forest (pairs V) S) (en : inside S T) (size : S.card = T.card-1)
    (p : V × V → ℝ) (δ : ℝ) (hd : 0 < δ) (dist : parts U (cut S p δ) = U.card)
    (A : Finset (V × V)) (ins : inside A U) (conn : spans (pairs V) A U)
    (ac : A.card = U.card-1) :
    ∃ D ⊆ S, Disjoint (S \ D) A ∧ Forest (pairs V) ((S \ D) ∪ A) ∧
      ((S \ D) ∪ A).card = S.card ∧ D.card = A.card ∧
      (∀ j ∈ D, 0 < p j) ∧
      charge T 1 (S.image p) (cut S p) (width (S.image p)) U = ∑ j ∈ D, p j := by
  obtain ⟨D,B,ds,ba,disj,f,c,layers,eq⟩ :=
    refund_exact T U 1 S A p ut un hf en size ins conn
  have db : D.card = B.card := by
    rw [Finset.card_union_of_disjoint disj, Finset.card_sdiff_of_subset ds] at c
    have := Finset.card_le_card ds
    omega
  have full := layers δ
  rw [cap_eq _ ut, dist, ← ac] at full
  have da := Finset.card_le_card ba
  have small := Finset.card_le_card (Finset.sdiff_subset (s := D) (t := light S p δ))
  have bEq : B = A := Finset.eq_of_subset_of_card_le ba (by omega)
  subst B
  have de : D \ light S p δ = D :=
    Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
  refine ⟨D,ds,disj,f,c,db,?_,eq⟩
  intro j hj
  have h := (Finset.mem_sdiff.mp (de.symm ▸ hj : j ∈ D \ light S p δ)).2
  exact hd.trans_le (le_of_not_gt (fun hlt => h (Finset.mem_filter.mpr ⟨ds hj,hlt⟩)))

end ST
