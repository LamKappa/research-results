import RP.SF165.Rate.Graph.Kinds
import RP.SF165.Rate.Graph.Contract

namespace R65.Rate.Graph.Zone
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {h i : E} {v : E → M}
  {Z : Zone G h} {S T X : Finset V} {r : Bool}

theorem xor_disjoint (h : Disjoint (Z.along S) (Z.along T)) :
    Z.along (Ends.xorSet S T) = Z.along S ∪ Z.along T := by
  ext e
  by_cases he : e ∈ Z.inside
  · have hn : ¬ (e ∈ G.cut S ∧ e ∈ G.cut T) := fun g =>
      disjoint_left.mp h (mem_along.mpr ⟨he,g.1⟩) (mem_along.mpr ⟨he,g.2⟩)
    simp only [mem_along,he,true_and,mem_union,Ends.mem_cut,Ends.xorSet,mem_union,mem_sdiff] at *
    tauto
  simp [he]

theorem count_difference (Z : Zone G h) (S T : Finset V) :
    (Z.along (S \ T)).card + (Z.along (T \ S)).card ≤
      (Z.along S).card + (Z.along T).card := by
  have cnt (U : Finset V) :
      (Z.along U).card = ∑ e ∈ Z.inside, if e ∈ G.cut U then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    apply congrArg Finset.card
    ext i; exact mem_along.trans mem_filter.symm
  simp only [cnt,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases a : G.a e ∈ S <;> by_cases b : G.b e ∈ S <;>
    by_cases c : G.a e ∈ T <;> by_cases d : G.b e ∈ T <;> simp [a,b,c,d]

theorem divide_edges (hn : ∀ i ∈ Z.along X, ¬(G.a i ∈ S ∧ G.b i ∈ S)) :
    (Z.along (S ∩ X)).card + (Z.along (S \ X)).card = (Z.along S).card := by
  have cnt (U : Finset V) :
      (Z.along U).card = ∑ e ∈ Z.inside, if e ∈ G.cut U then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    apply congrArg Finset.card
    ext i; exact mem_along.trans mem_filter.symm
  simp only [cnt,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hx : G.a e ∈ S → G.b e ∈ S → (G.a e ∈ X ↔ G.b e ∈ X) := by
    intro a b
    exact G.outside.mp (fun t => hn _ (mem_along.mpr ⟨he,t⟩) ⟨a,b⟩)
  by_cases a : G.a e ∈ S <;> by_cases b : G.b e ∈ S
  · simp [a,b,hx a b]
  · by_cases c : G.a e ∈ X <;> simp [a,b,c]
  · by_cases d : G.b e ∈ X <;> simp [a,b,d]
  simp [a,b]

def Side (Z : Zone G h) (r : Bool) (S : Finset V) :=
  S ⊆ Z.nodes ∧ ∀ t j, j ∈ Z.ports t → (Z.tip t j ∈ S ↔ t=r)

theorem Split.front (hs : Z.Split S) : Z.Side false S := by
  refine ⟨hs.sub,?_⟩
  rintro (_|_) e he
  · exact iff_of_true (hs.left_mem he) rfl
  exact iff_of_false (hs.right_out he) (by decide)

theorem Side.other (hs : Z.Side r S) (c : Code G v) : Z.Side (!r) (Z.nodes \ S) := by
  refine ⟨sdiff_subset,?_⟩
  intro t j hj
  rw [mem_sdiff,hs.2 _ _ hj]
  have h := Z.tip_in c hj
  cases r <;> cases t <;> simp [h]

theorem isolated_build (hs : S ⊆ Z.nodes) (hp : i ∈ Z.ports r) (hn : i ≠ h)
    (hu : ∀ t j,j ∈ Z.ports t → (Z.tip t j ∈ S ↔ t=r ∧ j=i)) :
    Z.Isolated r i S := by
  refine ⟨hs,⟨hp,hn,?_⟩,?_⟩
  · ext j
    rw [mem_attached,mem_singleton]
    constructor
    · exact fun h => ((hu _ _ h.1).mp h.2).2
    intro h; subst j; exact ⟨hp,(hu _ _ hp).mpr ⟨rfl,rfl⟩⟩
  ext j
  by_cases he : j ∈ Z.ports (!r)
  · have hn : (!r) ≠ r := by cases r <;> decide
    simp [he,hu _ _ he,hn]
  simp [he]

theorem side_pieces (c : Code G v) (hs : Z.Side r S) (hx : Z.Half r X i) :
    2 ≤ (Z.along (S ∩ X)).card ∧ 2 ≤ (Z.along (S \ X)).card := by
  obtain ⟨j,hj,_⟩ := other_half c hx
  have a : Z.Isolated r i (S ∩ X) := by
    refine isolated_build (inter_subset_left.trans hs.1) hx.1 hx.2.1 ?_
    intro t u h
    rw [mem_inter,hs.2 _ _ h]
    by_cases ht : t=r
    · subst t
      have hh : Z.tip r u ∈ X ↔ u=i := by
        simpa only [mem_attached,h,true_and,mem_singleton] using
          (show u ∈ Z.attached r X ↔ u ∈ ({i} : Finset E) by rw [hx.2.2])
      tauto
    tauto
  have b : Z.Isolated r j (S \ X) := by
    refine isolated_build (sdiff_subset.trans hs.1) hj.1 hj.2.1 ?_
    intro t u h
    rw [mem_sdiff,hs.2 _ _ h]
    by_cases ht : t=r
    · subst t
      have hh : Z.tip r u ∉ X ↔ u=j := by
        simpa only [mem_attached,h,true_and,mem_singleton,mem_sdiff,Z.tip_in c h] using
          (show u ∈ Z.attached r (Z.nodes \ X) ↔ u ∈ ({j} : Finset E) by rw [hj.2.2])
      tauto
    tauto
  exact ⟨a.card_min c,b.card_min c⟩

theorem divided_side (c : Code G v) (hs : Z.Side r S) (hx : Z.Half r X i)
    (hn : ∀ e ∈ Z.along X, ¬(G.a e ∈ S ∧ G.b e ∈ S)) :
    4 ≤ (Z.along S).card := by
  obtain ⟨h₁,h₂⟩ := side_pieces c hs hx
  exact (Nat.add_le_add h₁ h₂).trans_eq (divide_edges hn)

end
end R65.Rate.Graph.Zone
