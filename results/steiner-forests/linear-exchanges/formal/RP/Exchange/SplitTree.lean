import RP.Exchange.Projection
namespace Exchange.Resolved
open Finset Chain
open scoped Classical
noncomputable section
variable {d b n : ℕ} (g : Diagram d b n)

def augmentedTree := allChains g (Retained ∅)
theorem basic_subset : basic g ⊆ augmentedTree g := by
  rintro (e|a) h
  · exact (all_inl ..).mpr ((basic_inl ..).mp h)
  exact all_inr ..

theorem old_parents (e : Old d b n) : oldPoint (parent e) := by
  rcases e with ⟨i,j|p⟩
  · change oldPoint (up i j)
    unfold up
    split <;> exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

theorem transfer {x y : Vertex d b n} (h : g.route ∅ ∅ x y) :
    path g (basic g) (first (owner g) x) (first (owner g) y) := by
  induction h with
  | refl => exact .refl
  | snoc _ hs ih =>
    obtain ⟨e,he,heq⟩ := hs
    have hl : ∀ i : Bool, ∀ a : Link (owner g), a.1 = (pin g e i).1 → Sum.inr a ∈ basic g := by
      intro i a h
      rw [basic_inr,h]
      cases e with
      | inr x => simp at he
      | inl e =>
        cases i
        · exact ⟨_,rfl⟩
        exact old_parents e
    have hw := walk_in g e ((basic_inl g e).mpr (mem_listed.mpr he)) hl
    apply Research.PhysicalGraph.Reach.trans _ ih
    rcases heq with h'|h' <;> rw [h'] at hw
    · exact hw
    exact backwards _ hw

theorem basic_root (p : Vtx g) (h : oldPoint p.1) :
    path g (basic g) p (first (owner g) root) := by
  have ht := access g p (S:=basic g) fun a ha => (basic_inr ..).mpr (ha.symm ▸ h)
  apply Research.PhysicalGraph.Reach.trans _ (backwards _ ht)
  obtain ⟨_|e,he⟩ := h
  · rw [he]; exact .refl
  rw [he]; exact transfer g (g.old_connected e)

theorem basic_usable : usable g (basic g) := by
  have hv : ∀ p q, oldPoint p.1 → oldPoint q.1 → path g (basic g) p q := fun p q hp hq =>
    Research.PhysicalGraph.Reach.trans _ (basic_root _ p hp) (backwards _ (basic_root _ q hq))
  rintro _ _ (⟨v,rfl,rfl⟩|⟨v,rfl,rfl⟩|⟨x,y,_,_,rfl,rfl⟩) <;>
    exact hv _ _ ⟨_,rfl⟩ ⟨_,rfl⟩

theorem tree_touches (e : Arc g) (he : e ∈ basic g) :
    path g (basic g) ((graph g).ends e).1 (first (owner g) root) ∧
    path g (basic g) ((graph g).ends e).2 (first (owner g) root) := by
  rcases e with (p|x)|a
  · exact ⟨basic_root _ _ ⟨_,rfl⟩,basic_root _ _ (old_parents p)⟩
  · simp [Retained,tagSet] at he
  · exact ⟨basic_root _ _ ((basic_inr ..).mp he),basic_root _ _ ((basic_inr ..).mp he)⟩

theorem size_aug :
    (augmentedTree g).card + 1 + Fintype.card (Hub d b) = Fintype.card (Vtx g) := by
  have hc : (augmentedTree g).card =
      Fintype.card (Old d b n) + Fintype.card (Link (owner g)) := by
    have h := indicator' (augmentedTree g) 1
    rw [mul_one,Fintype.sum_sum_type,Fintype.sum_sum_type] at h
    simpa [augmentedTree, Retained,tagSet] using h.symm
  rw [hc,count_links,count_points,Fintype.card_sum (α:=Part d b n) (β:=Hub d b),
    Fintype.card_option]
  omega

def fixedOn (S : Finset (Arc g)) (f : Vtx g → Vtx g) :=
  ∀ e ∈ S, f ((graph g).ends e).1 = f ((graph g).ends e).2

theorem along {S : Finset (Arc g)} {f : Vtx g → Vtx g} (h : fixedOn g S f)
    {x y} (ht : path g S x y) : f x = f y := by
  induction ht with
  | refl => rfl
  | snoc _ hs ih =>
    obtain ⟨e,he,heq⟩ := hs
    specialize h _ (is_on.mp he)
    apply ih.trans
    rcases heq with h'|h' <;> rw [h'] at h
    · exact h
    exact h.symm

theorem class_limit (f : Vtx g → Vtx g) (h : fixedOn g (augmentedTree g) f) :
    (univ.image f).card ≤ 1 + Fintype.card (Hub d b) := by
  let cls := fun G : Hub d b => f (first (owner g) (.inr G))
  have he : univ.image f ⊆ insert (f (first (owner g) root)) (univ.image cls) := by
    intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    have hl := along _ h (access g p (S:=augmentedTree g) (fun _ _ => all_inr ..))
    rcases hp : p.1 with x|G
    · exact mem_insert.mpr (.inl (along _ h (larger _ (basic_subset g)
        (basic_root _ p ⟨_,hp⟩))))
    · exact mem_insert.mpr (.inr (mem_image.mpr ⟨G,mem_univ _, by rw [hp] at hl;exact hl⟩))
  exact (card_le_card he).trans ((card_insert_le ..).trans
    (by have := (card_image_le (s:=(univ : Finset (Hub d b))) (f:=cls))
        rw [card_univ] at this
        omega))

theorem separate {e : Arc g} (he : e ∈ augmentedTree g) :
    ∃ f, fixedOn g ((augmentedTree g).erase e) f ∧
          f ((graph g).ends e).1 ≠ f ((graph g).ends e).2 := by
  let Z := (augmentedTree g).erase e
  obtain ⟨f,hf,hc⟩ := link_labels (Z.image (graph g).ends) (id : Vtx g → Vtx g)
  have hz : fixedOn g Z f := fun e he => hf _ (mem_image_of_mem _ he)
  refine ⟨f,hz,?_⟩
  intro hh
  have hl : fixedOn g (augmentedTree g) f := by
    intro j hj
    by_cases h : j=e
    · subst j;exact hh
    exact hz _ (mem_erase.mpr ⟨h,hj⟩)
  have h₁ := class_limit g f hl
  specialize hc univ
  rw [card_univ] at hc
  have h₂ : Z.card+1 = (augmentedTree g).card := card_erase_add_one he
  have h₃ : (Z.image (graph g).ends).card ≤ Z.card := card_image_le
  have := size_aug g
  omega

theorem acyclic {e : Arc g} (he : e ∈ basic g) :
    ¬path g ((augmentedTree g).erase e) ((graph g).ends e).1 ((graph g).ends e).2 := by
  obtain ⟨_,hf,hne⟩ := separate _ (basic_subset _ he)
  exact fun ht => hne (along _ hf ht)

end
end Exchange.Resolved
