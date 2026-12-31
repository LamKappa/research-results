import RP.SF167.ClearTable
namespace R67.Parcel
open Finset Port
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S T B L : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D} {n t : ℕ} {u v : Prices D} {r : ℚ}
variable [Fintype E] {q : Probe D} {k : ℕ} {pr : V × V → ℚ}
variable {ι : Type} {l : Rules V D} {Q : Finset ι}
  {H₀ B₀ : ι → Finset (Mask D)} {d₀ : ι → Finset D} {charges : ι → Finset (Mask D) → ℚ}

omit [Fintype V] in
theorem sum_tasks (hq : ∀ e, 0 ≤ pr e)
    (ht : ∀ j ∈ Q, g.Job pr (d₀ j ∪ Pouch.collected f (B₀ j)) t (charges j (H₀ j)+∑ i ∈ B₀ j,u i))
    (hd : (Q : Set ι).PairwiseDisjoint B₀) :
    g.Job pr (Q.biUnion d₀ ∪ Pouch.collected f (Q.biUnion B₀)) (Q.card*t)
      ((∑ j ∈ Q,charges j (H₀ j)) + (∑ i ∈ Q.biUnion B₀,u i)) := by
  have h1 := Net.jobs_sum ht hq
  rw [sum_biUnion hd,←sum_add_distrib]
  exact h1.relax (by
    intro d hd
    rcases mem_union.mp hd with h|h
    · obtain ⟨j,hj,he⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨j,hj,mem_union_left _ he⟩
    obtain ⟨i,hi,r,rfl⟩ := Pouch.enters.mp h
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨j,hj,mem_union_right _ (Pouch.enters.mpr ⟨i,he,r,rfl⟩)⟩)
    le_rfl le_rfl

omit [Fintype V] in
theorem sum_offers {C : ι → Finset (Mask D)}
    (ht : ∀ j ∈ Q,OfferRow g f u l (d₀ j) (C j) k t (charges j))
    (hd : (Q : Set ι).PairwiseDisjoint C) (hs : ∀ j ∈ Q,C j ⊆ q.pool)
    (he : q.root=Q.biUnion d₀)
    (hn : Q.card ≤ n) (h0 : Certified g f u l q (n*k) (n*t)) :
    ∃ I : ι → Finset (Mask D),(∀ j ∈ Q,I j ⊆ C j) ∧
       (∑ i ∈ q.base,u i) ≤ ∑ j ∈ Q,charges j (I j) := by
  classical
  unfold OfferRow at ht
  choose! K hk hk' hkeep using ht
  have h1 : Q.biUnion K ⊆ q.pool := biUnion_subset.mpr fun j hj => (hk j hj).trans (hs j hj)
  have h2 : (Q.biUnion K).card ≤ n*k :=
    (card_biUnion_le_card_mul _ _ _ hk').trans (Nat.mul_le_mul_right _ hn)
  obtain ⟨pr,hq,hl,hc⟩ := h0 _ h1 h2
  have h3 (j) (hj : j ∈ Q) : C j \ K j ⊆ q.pool \ Q.biUnion K := by
    intro i hi
    obtain ⟨hi,hnot⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨hs j hj hi,?_⟩
    intro hm
    obtain ⟨j',hj',h'⟩ := mem_biUnion.mp hm
    by_cases he : j=j'
    · exact hnot (he.symm ▸ h')
    exact disjoint_left.mp (hd hj hj' he) hi (hk j' hj' h')
  have h4 (j) (hj : j ∈ Q) :=
    hkeep j hj _ (h3 j hj) (disjoint_left.mpr fun _ hi hh =>
      (mem_sdiff.mp hh).2 (mem_biUnion.mpr ⟨j,hj,hi⟩)) pr hl
  choose! I hi ht using h4
  have hdis : (Q : Set ι).PairwiseDisjoint K := fun i hi j hj ne =>
    (hd hi hj ne).mono (hk i hi) (hk j hj)
  have hj := sum_tasks (charges:=charges) (H₀:=I) (d₀:=d₀) (B₀:=K) hq ht hdis
  rw [he] at hc
  exact ⟨I,hi,le_of_add_le_add_right (hc _ (hj.relax (Subset.refl _) (Nat.mul_le_mul_right _ hn) le_rfl))⟩

end

end R67.Parcel
