import RP.SF167.Sides
/-! A finite version of (P5). A color denotes a factor of the true
forest, not an algorithmic group. Only the chronology of marked rows
and the cographic simplicity bound enter this count. -/
namespace R67
noncomputable section
open Finset Module Submodule
open scoped Classical

variable {M I K : Type} [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
    [DecidableEq I] [DecidableEq K]

structure Factors (v : I → M) (col : I → K) (A : Finset I) : Prop where
  live : ∀ i ∈ A, v i ≠ 0
  sparse : ∀ B ⊆ A, B.card ≤ dim (rows v B) ∨ B.card + 3 ≤ 3*dim (rows v B)
  project : ∀ c : K, ∃ L : M →ₗ[Bit] M, ∀ i ∈ A, L (v i) = if col i = c then v i else 0

namespace Factors
variable {v : I → M} {col : I → K} {A M₁ O : Finset I}
  (f : Factors v col A)

include f
omit [FiniteDimensional Bit M] [DecidableEq I] in
theorem mono {B : Finset I} (h : B ⊆ A) : Factors v col B := by
  refine ⟨fun i hi => f.live _ (h hi),fun _ hs => f.sparse _ (hs.trans h),?_⟩
  intro c
  obtain ⟨L,hL⟩ := f.project c
  exact ⟨L,fun i hi => hL i (h hi)⟩

theorem split_dim {B C : Finset I} (hb : B ⊆ A) (hc : C ⊆ A) {c : K}
    (hB : ∀ i ∈ B, col i = c) (hC : ∀ i ∈ C, col i ≠ c) :
    dim (rows v (B ∪ C)) = dim (rows v B) + dim (rows v C) := by
  obtain ⟨L,hL⟩ := f.project c
  have hi : rows v B ≤ (L - LinearMap.id).ker := by
    apply rows_le.mpr
    intro i h
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,hL i (hb h),
        ite_eq_left (hB _ h),sub_self]
  have hz : rows v C ≤ L.ker := by
    apply rows_le.mpr
    intro i h
    rw [LinearMap.mem_ker,hL i (hc h),ite_eq_right (hC _ h)]
  have he : rows v B ⊓ rows v C = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h1 := LinearMap.mem_ker.mp (hi (Submodule.mem_inf.mp hx).1)
    have h2 := LinearMap.mem_ker.mp (hz (Submodule.mem_inf.mp hx).2)
    rw [LinearMap.sub_apply,LinearMap.id_apply,h2,zero_sub,neg_eq_zero] at h1
    exact (Submodule.mem_bot Bit).mpr h1
  rw [rows_union]
  have h0 := finrank_sup_add_finrank_inf_eq (rows v B) (rows v C)
  rw [he] at h0
  simpa only [dim,finrank_bot,Nat.add_zero] using h0

/-- Only one marked class per factor. -/
theorem mass_bound (hm : M₁ ⊆ A) (hi : Set.InjOn col M₁) :
    A.card + 2*M₁.card ≤ 3*dim (rows v A) := by
  induction A using Finset.strongInductionOn generalizing M₁ with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he|⟨i,hiA⟩
    · have h0 := card_le_card hm
      simp only [he,card_empty] at *
      omega
    let B := A.filter (fun j => col j = col i)
    let C := A \ B
    have hba : B ⊆ A := filter_subset _ _
    have hca : C ⊆ A := sdiff_subset
    have hb : B.Nonempty := ⟨i,mem_filter.mpr ⟨hiA,rfl⟩⟩
    have hB (j) (hj : j ∈ B) := (mem_filter.mp hj).2
    have hC (j) (hj : j ∈ C) : col j ≠ col i := by
      obtain ⟨hj',hn⟩ := mem_sdiff.mp hj
      exact fun h => hn (mem_filter.mpr ⟨hj',h⟩)
    have hsplit := f.split_dim hba hca hB hC
    rw [show B ∪ C = A from union_sdiff_of_subset hba] at hsplit
    have hrec := ih C (sdiff_ssubset hba hb) (f.mono hca)
      (show M₁ \ B ⊆ C from sdiff_subset_sdiff hm (Subset.refl _))
      (hi.mono (show (↑(M₁ \ B) : Set I) ⊆ M₁ from fun _ h => (mem_sdiff.mp h).1))
    have hsize : (M₁ ∩ B).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro j hj k hk
      obtain ⟨hj1,hj2⟩ := mem_inter.mp hj
      obtain ⟨hk1,hk2⟩ := mem_inter.mp hk
      exact hi hj1 hk1 ((hB _ hj2).trans (hB _ hk2).symm)
    have hbound := f.sparse B hba
    have h0 := card_le_card (inter_subset_right (s₁:=M₁) (s₂:=B))
    have h1 := card_sdiff_add_card_inter M₁ B
    have h2 : C.card = A.card - B.card := card_sdiff_of_subset hba
    have h3 := card_le_card hba
    omega

end Factors


/-- At a fixed threshold retain the classes A with a partner. M₁ are
the marked ones. O are those which can be paired with another mark.
The partner of an unmarked class is marked. -/
structure Layer (v : I → M) (col : I → K) (A M₁ O : Finset I)
    (n : I → I) (τ : I → ℚ) extends Factors v col A where
  mark : M₁ ⊆ A
  both : O ⊆ M₁
  unique : Set.InjOn col M₁
  neighbor : ∀ i ∈ A, n i ∈ A
  different : ∀ i ∈ A, col (n i) ≠ col i
  adjacent : ∀ i ∈ A, i ∉ M₁ → n i ∈ M₁
  inside : ∀ i ∈ O, n i ∈ O
  before : ∀ i ∈ M₁ \ O, ∀ j ∈ M₁, col (n i) = col j → τ i < τ j

namespace Layer
variable {v : I → M} {col : I → K} {A M₁ O : Finset I} {n : I → I} {τ : I → ℚ}
  (h : Layer v col A M₁ O n τ)
def link (v : I → M) (n : I → I) (i : I) := v i + v (n i)

include h
omit [FiniteDimensional Bit M] in
theorem projection (i : I) (hi : i ∈ M₁) :
    ∃ L : M →ₗ[Bit] M, L (link v n i) ≠ 0 ∧
      ∀ j ∈ M₁, j ≠ i → col (n j) ≠ col i → L (link v n j) = 0 := by
  have hA := h.mark hi
  obtain ⟨L,hL⟩ := h.project (col i)
  refine ⟨L,?_,?_⟩
  · unfold link
    rw [map_add,hL _ hA,hL _ (h.neighbor _ hA),ite_eq_left rfl,
      ite_eq_right (h.different _ hA),add_zero]
    exact h.live _ hA
  · intro j hj hne hc
    have hne' : col j ≠ col i := fun e => hne (h.unique hj hi e)
    unfold link
    rw [map_add,hL _ (h.mark hj),hL _ (h.neighbor _ (h.mark hj)),ite_eq_right hne',ite_eq_right hc,add_zero]

theorem both_bound : O.card ≤ 2*dim (rows (link v n) O) := by
  obtain ⟨T,ht,hk,he⟩ := row_basis (link v n) O
  have sub : O ⊆ T ∪ T.image n := by
    intro i hi
    by_contra hni
    obtain ⟨L,hL,hz⟩ := h.projection _ (h.both hi)
    have hs : rows (link v n) T ≤ L.ker := by
      apply rows_le.mpr
      intro j hj
      have hj' := ht hj
      apply LinearMap.mem_ker.mpr
      refine hz j (h.both hj') (fun e => hni (mem_union_left _ (e ▸ hj))) ?_
      intro eq
      have hn := h.unique (h.both (h.inside j hj')) (h.both hi) eq
      exact hni (mem_union_right _ (mem_image.mpr ⟨j,hj,hn⟩))
    apply hL
    apply LinearMap.mem_ker.mp
    apply hs
    rw [← he]
    exact row_mem _ hi
  have hh := (card_le_card sub).trans (card_union_le _ _)
  have hi := card_image_le (s:=T) (f:=n)
  omega


theorem triangular (S : Finset I) (hs : S ⊆ M₁ \ O) :
    dim (rows (link v n) (S ∪ O)) = dim (rows (link v n) O) + S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · simp [he]
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image τ hne
    obtain ⟨hm,ho⟩ := mem_sdiff.mp (hs hi)
    obtain ⟨L,hL,hz⟩ := h.projection _ hm
    have h0 : rows (link v n) (S.erase i ∪ O) ≤ L.ker := by
      apply rows_le.mpr
      intro j hj
      apply LinearMap.mem_ker.mpr
      rcases mem_union.mp hj with hS|hO
      · obtain ⟨hne',hS'⟩ := mem_erase.mp hS
        exact hz _ (mem_sdiff.mp (hs hS')).1 hne'
          (fun eq => (hmin _ hS').not_gt (h.before _ (hs hS') i hm eq))
      · refine hz _ (h.both hO) (fun h' => ho (h' ▸ hO)) ?_
        intro eq
        have hn := h.unique (h.both (h.inside _ hO)) hm eq
        exact ho (hn ▸ h.inside _ hO)
    have h1 : link v n i ∉ rows (link v n) (S.erase i ∪ O) :=
      fun h' => hL (LinearMap.mem_ker.mp (h0 h'))
    have h2 := ih (S.erase i) (erase_ssubset hi) ((erase_subset _ _).trans hs)
    have hu : S ∪ O = insert i (S.erase i ∪ O) := by rw [← insert_union,insert_erase hi]
    rw [hu,rows_insert,dim_inc h1,h2,card_erase_of_mem hi]
    have hp := card_pos.mpr hne
    omega

theorem layer_count : A.card + O.card ≤ 4*dim (rows (link v n) A) := by
  let U := rows v M₁
  let R := rows (link v n) A
  let R₀ := rows (link v n) O
  have hs : rows v A ≤ R ⊔ U := by
    apply rows_le.mpr
    intro i hi
    by_cases hm : i ∈ M₁
    · exact (show U ≤ R ⊔ U from le_sup_right) (row_mem _ hm)
    have h1 : link v n i ∈ R ⊔ U :=
      (show R ≤ R ⊔ U from le_sup_left) (row_mem _ hi)
    have h2 : v (n i) ∈ R ⊔ U :=
      (show U ≤ R ⊔ U from le_sup_right) (row_mem _ (h.adjacent _ hi hm))
    simpa only [link,add_sub_cancel_right] using (R ⊔ U).sub_mem h1 h2
  have hi : R₀ ≤ R ⊓ U := by
    apply le_inf (rows_mono _ (h.both.trans h.mark))
    apply rows_le.mpr
    intro i hi
    exact U.add_mem (row_mem _ (h.both hi)) (row_mem _ (h.both (h.inside _ hi)))
  have hs1 : dim (rows v A) + dim R₀ ≤ dim R + dim U :=
    (Nat.add_le_add (dim_mono hs) (dim_mono hi)).trans_eq (finrank_sup_add_finrank_inf_eq R U)
  have htri := h.triangular (M₁ \ O) (Subset.refl _)
  rw [sdiff_union_of_subset h.both,card_sdiff_of_subset h.both] at htri
  have hs2 := dim_mono (rows_mono (link v n) h.mark)
  have hs3 := h.toFactors.mass_bound h.mark h.unique
  have hs4 := dim_rows_le v M₁
  have hs5 := h.both_bound
  have hs6 := card_le_card h.both
  unfold R R₀ U at hs1
  omega

end Layer
end
end R67
