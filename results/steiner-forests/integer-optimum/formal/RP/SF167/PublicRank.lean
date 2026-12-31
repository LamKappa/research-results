import RP.SF167.Contour
namespace R67.Hierarchy
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq V]
    {A H S G K R : Finset (Finset V)} {X Y : Finset V} {x : V}

variable {g : Net V E D}

theorem laminar.sub (h : laminar H) (hs : S ⊆ H) : laminar S :=
  fun x X hx Y hy => h x X (filter_subset_filter (fun A => x ∈ A) hs hx)
    Y (filter_subset_filter (fun A => x ∈ A) hs hy)

theorem code (hd : Disjoint A G) (hl : laminar (A ∪ G)) :
    PotentialCode (fun i : ↥A => Net.shortRow (vector g) G i.val)
      (fun i => tone g (A ∪ G) (below (A ∪ G) i.val))
      (fun i => tone g (A ∪ G) (above (A ∪ G) i.val)) := by
  refine ⟨fun t => forward hd hl t,?_⟩
  intro w hw
  obtain ⟨v,hv⟩ := backward hd w hw
  exact ⟨fun c => c v,fun X =>
    (hv X).symm.trans (tone_diff (mem_union_left _ X.property) v)⟩

theorem sparse (ha : A ⊆ H) (hg : G ⊆ H) (hl : laminar H)
    (hn : ∀ i ∈ A, Net.shortRow (vector g) G i ≠ 0)
    (hi : Set.InjOn (Net.shortRow (vector g) G) A) :
    A.card ≤ 3*dim (rows (Net.shortRow (vector g) G) A) := by
  have hd : Disjoint A G := by
    apply disjoint_left.mpr
    intro i h1 h2
    apply hn i h1
    exact (Submodule.Quotient.mk_eq_zero _).mpr (row_mem (vector g) h2)
  have hs := (code (g:=g) hd (hl.sub (union_subset ha hg))).sparse
    (fun i => hn _ i.property) (fun i j he => Subtype.ext (hi i.property j.property he))
  have im : rows (fun i : ↥A => Net.shortRow (vector g) G i.val) univ =
      rows (Net.shortRow (vector g) G) A := by
    unfold rows
    congr 1
    ext x
    constructor
    · rintro ⟨i,_,hi⟩
      exact ⟨_,i.property,hi⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨⟨i,hi⟩,mem_univ _,he⟩
  rw [im,Fintype.card_coe] at hs
  omega

variable [Fintype D]

theorem represented (hl : laminar H) {U : Submodule Bit (Mask D)}
    (hg : G ⊆ H) (hu : U=rows (vector g) G)
    {ι : Type} (T : Finset ι) (w : ι → (Mask D ⧸ U))
    (hw : ∀ i ∈ T,∃ X ∈ H,U.mkQ (vector g X)=w i)
    (hn : ∀ i ∈ T,w i ≠ 0) (hi : Set.InjOn w T) :
    T.card ≤ 3*dim (rows w T) := by
  subst U
  have hx (i) : ∃ X,i ∈ T → X ∈ H ∧ Net.shortRow (vector g) G X=w i := by
    by_cases hh : i ∈ T
    · obtain ⟨X,h₁,h₂⟩ := hw i hh
      exact ⟨X,fun _ => ⟨h₁,h₂⟩⟩
    exact ⟨∅,fun he => (hh he).elim⟩
  choose f hf using hx
  have hh : T.image f ⊆ H := by
    intro Y hy
    obtain ⟨i,he,rfl⟩ := mem_image.mp hy
    exact (hf _ he).1
  have ha : Set.InjOn f T := by
    intro i h1 j h2 he
    exact hi h1 h2 ((hf i h1).2.symm.trans ((congrArg _ he).trans (hf j h2).2))
  have ho : Set.InjOn (Net.shortRow (vector g) G) (T.image f) := by
    intro X h1 Y h2 he
    obtain ⟨i,hX,rfl⟩ := mem_image.mp h1
    obtain ⟨j,hY,rfl⟩ := mem_image.mp h2
    exact congrArg f (hi hX hY ((hf i hX).2.symm.trans (he.trans (hf j hY).2)))
  have ht : ∀ i ∈ T.image f,Net.shortRow (vector g) G i ≠ 0 := by
    intro X hX
    obtain ⟨i,h1,rfl⟩ := mem_image.mp hX
    exact (hf i h1).2.symm ▸ hn i h1
  have hs : rows (Net.shortRow (vector g) G) (T.image f) ≤ rows w T := by
    apply rows_le.mpr
    intro X hX
    obtain ⟨i,h1,rfl⟩ := mem_image.mp hX
    rw [(hf i h1).2]
    exact row_mem _ h1
  exact (card_image_iff.mpr ha).symm.trans_le
    ((sparse hh hg hl ht ho).trans (Nat.mul_le_mul_left _ (dim_mono hs)))

end
end R67.Hierarchy
