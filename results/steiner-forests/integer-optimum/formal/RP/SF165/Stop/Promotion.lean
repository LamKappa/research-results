import RP.SF165.Stop.Board

/-! Rank here counts occupied comparison classes only. If a new real
edge eliminates a class at the finer level then it must do so also after
adding the old temporary links. The union is a forest, so a route in
both graphs would already be present in their intersection. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

namespace Rank

omit [Fintype V] [DecidableEq V] in
theorem common (hf : g.forest G) (hs : F ⊆ G) (ht : T ⊆ G)
    (hw : g.walk F x y) (hv : g.walk T x y) :
    g.walk (F ∩ T) x y :=
  g.lift_walk (g.path_walk hf (g.lift_walk hw hs))
    (subset_inter (g.path_min hw hs) (g.path_min hv ht))

theorem gain (hf : g.forest (F ∪ K)) (hd : Disjoint F K)
    (hr : R ⊆ F) (he : e ∈ F) (S : Finset V) :
    g.spread R S + g.spread (insert e R ∪ K) S ≤
      g.spread (insert e R) S + g.spread (R ∪ K) S := by
  have hr' : R ∪ K ⊆ insert e R ∪ K := union_subset_union (subset_insert _ _) (Subset.refl _)
  have hl : g.spread (insert e R ∪ K) S ≤ g.spread (R ∪ K) S :=
    g.spread_anti fun _ _ _ _ hw => g.lift_walk hw hr'
  by_cases hm : ∀ x ∈ S, ∀ y ∈ S, g.walk (insert e R) x y → g.walk R x y
  · exact Nat.add_le_add (g.spread_anti hm) hl
  push Not at hm
  obtain ⟨x,hx,y,hy,hw,hn⟩ := hm
  have hno : ¬g.walk (R ∪ K) x y := by
    intro h
    have h₁ := common hf ((insert_subset he hr).trans subset_union_left)
      (union_subset_union hr (Subset.refl _)) hw h
    apply hn
    apply g.lift_walk h₁
    intro i hi
    obtain ⟨h₂,h₃⟩ := mem_inter.mp hi
    rcases mem_insert.mp h₂ with rfl|hh
    · exact (mem_union.mp h₃).resolve_right (disjoint_left.mp hd he)
    exact hh
  have hs := g.spread_strict hr' hx hy hno (g.lift_walk hw subset_union_left)
  have hu := g.spread_insert R S e
  omega

theorem promote (hf : g.forest (F ∪ K)) (hd : Disjoint F K) (hr : R ⊆ F)
    (S : Finset V) :
    g.spread R S + g.spread (F ∪ K) S ≤ g.spread F S + g.spread (R ∪ K) S := by
  have step (T : Finset E) (ht : T ⊆ F) :
      g.spread R S + g.spread ((T ∪ R) ∪ K) S ≤
      g.spread (T ∪ R) S + g.spread (R ∪ K) S := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert e T _ ih =>
      obtain ⟨he,hT⟩ := insert_subset_iff.mp ht
      have hu := gain hf hd (union_subset hT hr) he S
      have hh := ih hT
      rw [insert_union]
      omega
  simpa only [union_eq_left.mpr hr] using step F (Subset.refl _)

theorem same (g : Net V E D) (F : Finset E) (A : Finset V) (p : V → Prop)
    (h : ∀ v ∈ A, ∃ y ∈ A, ¬p y ∧ g.walk F v y) :
    g.spread F A ≤ (A.filter (fun v => ¬p v)).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f:=g.block F))
  intro U hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,hp,hw⟩ := h _ hx
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hp⟩,(g.block_eq.mpr hw).symm⟩

theorem massive {test : V → Prop} (hf : g.forest (F ∪ K)) (hd : Disjoint F K) (hr : R ⊆ F)
    (ha : g.independent R A)
    (hp : ∀ v ∈ A, ∃ y ∈ A, ¬test y ∧ g.walk (R ∪ K) v y) :
    (A.filter test).card + g.spread (F ∪ K) A ≤ g.spread F A := by
  have hh := promote hf hd hr A
  have hR : g.spread R A = A.card := g.independent_card ha
  have he := same g (R ∪ K) A test hp
  have hu : (A.filter test).card + (A.filter (fun v => ¬test v)).card = A.card :=
    card_filter_add_card_filter_not test
  omega

end Rank

end
end R65.Stop
