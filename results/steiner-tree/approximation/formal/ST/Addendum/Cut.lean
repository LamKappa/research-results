import ST.Addendum.Leaf
/-! Splitting at a terminal of degree at least two. The edge leading
    away from the terminal is included in the far side, so both pieces
    contain the same terminal and their edge sets form a partition. -/
namespace ST.Full
open KSum Physical
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {T Q : Finset V} {F : Finset E} {x y : V} {e : E}

structure Cut (G : Network V E) (T Q : Finset V) (F : Finset E) where
  A : Finset E
  B : Finset E
  X : Finset V
  Y : Finset V
  subA : A ⊂ F
  subB : B ⊂ F
  disjoint : Disjoint A B
  union : A ∪ B = F
  onlyX : X ⊆ T
  onlyY : Y ⊆ T
  spanX : spans G A X
  spanY : spans G B Y
  cover : Q ⊆ X ∪ Y
  overlap : (X ∩ Y).Nonempty

noncomputable def wing (G : Network V E) (Q : Finset V) (A : Finset E) (x : V) := by
  classical
  exact insert x (Q.filter fun i => Reach G A x i)

theorem wing_eq : x ∈ wing G Q F y ↔ x = y ∨ (x∈Q ∧ Reach G F y x) := by
  classical
  rw [wing, Finset.mem_insert, Finset.mem_filter]

theorem wing_ok (G : Network V E) (Q : Finset V) (A : Finset E) (x : V) :
    spans G A (wing G Q A x) := by
  have at_x (v) (k : v∈wing G Q A x) : Reach G A x v := by
    rcases wing_eq.mp k with rfl|p
    · exact .refl
    exact p.2
  exact fun u hu v hv => (rev (at_x u hu)).trans (at_x v hv)

theorem split_fork (tr : Tree G Q F) (sub : Q ⊆ T) (b : Fork G T F) :
    Nonempty (Cut G T Q F) := by
  classical
  obtain ⟨x,xt,e,he,f,hf,ne,a,d⟩ := b
  obtain ⟨y,p⟩ := a.order
  have sep := separated tr he p
  let D := F.erase e
  let A := Normalize.side G D x
  let B := F \ A
  have ad : A ⊆ D := Normalize.side_subset G D x
  have af : A ⊂ F := lt_of_le_of_lt ad (Finset.erase_ssubset he)
  have fd : f ∈ D := Finset.mem_erase.mpr ⟨ne.symm,hf⟩
  have fa : f ∈ A := by
    have path : Reach G D x (G.ends f).1 := by
      rcases d with u|u
      · rw [u]
      rw [←u]
      exact rev (step fd)
    exact Finset.mem_filter.mpr ⟨fd,path⟩
  have bf : B ⊂ F :=
    ⟨Finset.sdiff_subset,fun h => (Finset.mem_sdiff.mp (h hf)).2 fa⟩
  have eb : e ∈ B := Finset.mem_sdiff.mpr ⟨he,fun k => (Finset.notMem_erase e F) (ad k)⟩
  have db : D \ A ⊆ B :=
    fun _ k => Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp k).1,
      (Finset.mem_sdiff.mp k).2⟩
  have at_t (H : Finset E) : wing G Q H x ⊆ T := by
    intro v hv
    rcases wing_eq.mp hv with rfl|k
    · exact xt
    exact sub k.1
  refine ⟨⟨A,B,wing G Q A x,wing G Q B x,af,bf,?_,Finset.union_sdiff_of_subset af.1,
    at_t A,at_t B,wing_ok G Q A x,wing_ok G Q B x,?_,?_⟩⟩
  · exact Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp k).2 h
  · intro v hv
    rcases (Normalize.reach_split G he p sep).mp (attached tr he a v hv) with l | r
    · exact Finset.mem_union_left _ (wing_eq.mpr (.inr ⟨hv,l⟩))
    exact Finset.mem_union_right _ (wing_eq.mpr (.inr ⟨hv,(follow eb p).trans
      (reach_mono G db r)⟩))
  exact ⟨x,Finset.mem_inter.mpr ⟨wing_eq.mpr (.inl rfl),wing_eq.mpr (.inl rfl)⟩⟩

noncomputable def rank (Q : Finset V) (p : V → V) : ℝ := (parts Q p - 1 : ℕ)

theorem Cut.bound (s : Cut G T Q F) (p : V → V) :
    rank Q p ≤ rank s.X p + rank s.Y p := by
  obtain ⟨v,hv⟩ := s.overlap
  obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hv
  have k : 0 < (s.X.image p ∩ s.Y.image p).card :=
    Finset.card_pos.mpr ⟨p v,Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem p hx,Finset.mem_image_of_mem p hy⟩⟩
  have e := Finset.card_union_add_card_inter (s.X.image p) (s.Y.image p)
  have g := Finset.card_le_card (Finset.image_mono p s.cover)
  rw [Finset.image_union] at g
  have a : parts Q p - 1 ≤ (parts s.X p - 1) + (parts s.Y p - 1) := by
    unfold parts;omega
  unfold rank; exact_mod_cast a

theorem Cut.cost (s : Cut G T Q F) (c : E → ℝ) : bill c s.A + bill c s.B = bill c F := by
  rw [bill,bill,bill,← Finset.sum_union s.disjoint,s.union]

end ST.Full
