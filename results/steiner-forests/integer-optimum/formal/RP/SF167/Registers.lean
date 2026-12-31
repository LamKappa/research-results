import RP.SF167.AtPort
namespace R67.Parcel
open Finset Port
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S S' L B : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → D}

noncomputable section
variable {n : ℕ} {v u : Mask D → ℚ} {r : Mask D → Bool}

/-- Fold over the given index set, even if a full ambient instance exists. -/
def decideOn {X : Type} (S : Finset X) (p : X → Prop) [DecidablePred p] :
    Decidable (∀ x ∈ S,p x) := Finset.decidableDforallFinset

def filterPairs {X Y : Type} [DecidableEq X] [DecidableEq Y] (A : Finset X)
    (B : X → Finset Y) (Z : Finset (X × Y)) :=
  @Finset.filter X (fun i => ∀ j ∈ B i,(i,j) ∈ Z)
     (fun i => decideOn (B i) (fun j => (i,j) ∈ Z)) A

def alphabet (S : Finset (Mask D)) :=
  univ.image fun w : ↥S → Bit => ∑ i : ↥S,w i • i.val

omit [DecidableEq D] in
theorem in_alphabet : i ∈ alphabet S ↔ i ∈ rows id S := by
  rw [alphabet,mem_image,row_sum_iff]
  simp only [mem_univ,true_and,id_eq]

omit [DecidableEq D] in
theorem word_cap (hs : S.card ≤ n) : (alphabet S).card ≤ 2^n := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_coe,ZMod.card]
  exact Nat.pow_le_pow_right (by decide) hs

def screen (A : Finset D) (S : Finset (Mask D)) :=
  ∀ z ∈ alphabet S,(∀ d ∈ A,z d=0) → z=0

instance test_screen (A : Finset D) (S : Finset (Mask D)) : Decidable (screen A S) := by
  unfold screen
  refine @decideOn _ (alphabet S) (fun z => (∀ d ∈ A,z d=0) → z=0) ?_
  intro z
  let _ : Decidable (∀ d ∈ A,z d=0) := decideOn A (fun d => z d=0)
  infer_instance

omit [DecidableEq D] in
theorem screen_iff : screen A S ↔ Resolves A S := by
  simp only [screen,in_alphabet,Resolves]

def complete (H S : Finset (Mask D)) := H.filter fun i => i ∈ alphabet S

omit [DecidableEq D] in
theorem full_span (hs : S ⊆ H) : rows id (complete H S) = rows id S := by
  apply le_antisymm
  · exact rows_le.mpr (fun _ h => in_alphabet.mp (mem_filter.mp h).2)
  exact rows_mono id fun _ h => mem_filter.mpr ⟨hs h,in_alphabet.mpr (row_mem id h)⟩

omit [DecidableEq D] in
theorem coord_size (hr : Resolves A S) : dim (rows id S) ≤ A.card := by
  let z : Mask D →ₗ[Bit] (↥A → Bit) := {
    toFun x d := x d.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hh : faithful z (rows id S) := by
    intro x hx h0
    exact hr x hx (fun d hd => congrFun h0 ⟨d,hd⟩)
  rw [← dim_transport hh]
  have he := Submodule.finrank_le ((rows id S).map z)
  simpa [dim,Module.finrank_pi] using he

def baseList (H : Finset (Mask D)) (n : ℕ) :=
  (((bounded univ n) ×ˢ (bounded H n)).filter fun t => screen t.1 t.2).image
    (fun t => (t.1,complete H t.2))

theorem rows_ready (hv : B ⊆ H) (hr : Resolves A B) (hc : A.card ≤ n) :
    ∃ B', (A,B') ∈ baseList H n ∧ B ⊆ B' := by
  obtain ⟨S,h1,h2,h3⟩ := row_basis id B
  have hs : screen A S := screen_iff.mpr fun i hi => hr _ (h3.symm ▸ hi)
  have ht := bounded_iff.mpr (And.intro (h1.trans hv) (h2.le.trans ((coord_size hr).trans hc)))
  refine ⟨complete H S,mem_image.mpr ⟨(A,S),mem_filter.mpr ⟨mem_product.mpr
    ⟨bounded_iff.mpr ⟨subset_univ _,hc⟩,ht⟩,hs⟩,rfl⟩,?_⟩
  exact fun i hi => mem_filter.mpr ⟨hv hi,in_alphabet.mpr (h3 ▸ row_mem id hi)⟩

theorem rows_ok (h : (A,B) ∈ baseList H n) :
    B ⊆ H ∧ Resolves A B ∧ A.card ≤ n := by
  obtain ⟨⟨A',S⟩,h₁,he⟩ := mem_image.mp h
  cases he
  obtain ⟨h₂,h₃⟩ := mem_filter.mp h₁
  obtain ⟨h₄,h₅⟩ := mem_product.mp h₂
  refine ⟨filter_subset _ _,?_,(bounded_iff.mp h₄).2⟩
  exact fun z hz => screen_iff.mp h₃ _ (by rwa [full_span (bounded_iff.mp h₅).1] at hz)


variable {f' : Mask D → Finset (Mask D)}

def fitted (f : Mask D → Finset (Mask D)) (S : Finset (Mask D)) :=
  S.filter fun i => f i ⊆ S

def registered (H : Finset (Mask D)) (n : ℕ) (f : Mask D → Finset (Mask D)) :=
  (baseList H n).image fun x => (x.1,fitted f x.2)

theorem register (hv : B ⊆ H) (hm : ∀ i ∈ H,i ∈ f' i ∧ f' i ⊆ H)
    (hr : Resolves A (B.biUnion f')) (hc : A.card ≤ n) :
    ∃ L,(A,L) ∈ registered H n f' ∧ B ⊆ L := by
  obtain ⟨W,hw,hs⟩ := rows_ready
    (show B.biUnion f' ⊆ H from biUnion_subset.mpr (fun i hi => (hm i (hv hi)).2)) hr hc
  refine ⟨fitted f' W,mem_image.mpr ⟨(A,W),hw,rfl⟩,?_⟩
  intro i hi
  have hx : f' i ⊆ W := (subset_biUnion_of_mem f' hi).trans hs
  exact mem_filter.mpr ⟨hx (hm i (hv hi)).1,hx⟩

theorem registration (ha : (A,L) ∈ registered H n f') :
    L ⊆ H ∧ Resolves A (L.biUnion f') ∧ A.card ≤ n := by
  obtain ⟨⟨A',S⟩,hw,hh⟩ := mem_image.mp ha
  cases hh
  obtain ⟨hv,hr,hc⟩ := rows_ok hw
  have hs : (fitted f' S).biUnion f' ⊆ S :=
    biUnion_subset.mpr fun _ hi => (mem_filter.mp hi).2
  exact ⟨(filter_subset ..).trans hv,fun x hx => hr x (rows_mono id hs hx),hc⟩

theorem size (H : Finset (Mask D)) (n : ℕ) (f : Mask D → Finset (Mask D)) :
    (registered H n f).card ≤ (Fintype.card D+1)^n*(H.card+1)^n := by
  have h (A : Type) [DecidableEq A] (Y : Finset A) :
      (bounded Y n).card ≤ (Y.card+1)^n :=
    (picks_bound _ _).trans (Nat.pow_le_pow_right (by omega) (min_le_right _ _))
  refine card_image_le.trans (card_image_le.trans ((card_filter_le ..).trans ?_))
  rw [card_product,← card_univ]
  exact Nat.mul_le_mul (h ..) (h ..)

end
end R67.Parcel
