import DD.Scale.Project
import DD.Scale.Stitch
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : Network V E}
    {f g : V → V} {T : Finset V} {r t x y : V} {vs es' : List V}
    {es : List E} {P L : Finset E} {w : E → ℚ} {b : ℚ} {A : Finset (Edge V E)}

def repair (G : Network V E) (w : E → ℚ) (vs : List V) (es : List E) (f : V → V)
    (r : V) (U : List V) (b : ℚ) (A : Finset (Edge V E)) :=
  stitch G w vs es f r (projection A) (pairs G w es U b)

theorem repaid (v : ∀ i, i ∈ vs) (q : ∀ i, i ∈ es) (p : ∀ i, 0 ≤ w i) (bn : 0 ≤ b)
    (up : Level G (fee w) T es.toFinset b g)
    (spec : es'.toFinset = bucket T g t)
    (ne : es'.toFinset.Nonempty)
    (h : spans (augment G f r) A (insert r (es'.toFinset.image f))) :
    let Y := repair G w vs es f r es' b A
    (∀ x ∈ es'.toFinset, ∀ y ∈ es'.toFinset,
      colors G f r vs es Y x = colors G f r vs es Y y) ∧
    bill (fee w) Y ≤ bill (fee (charge w b)) A := by
  intro Y
  have test (z) (hz : z ∈ pairs G w es es' b) :
      check G w es b z.1 z.2 ∧ z.1 ∈ es'.toFinset ∧ z.2 ∈ es'.toFinset := by
    obtain ⟨u,m⟩ := List.mem_filter.mp hz
    obtain ⟨i,j⟩ := List.mem_product.mp u
    exact ⟨m,List.mem_toFinset.mpr i,List.mem_toFinset.mpr j⟩
  have data := stitched q p bn test vs f r (projection A)
  refine ⟨?_,?_⟩
  · intro x hx y hy
    have left := inside.mp (spec ▸ hx : x ∈ bucket T g t)
    have right := inside.mp (spec ▸ hy : y ∈ bucket T g t)
    refine up.traces (colors G f r vs es Y) es'.toFinset ?_ ?_ hx
      (left.2.trans right.2.symm)
    · rw [spec];exact fun _ e _ hv eq => inside.mpr ⟨hv,eq.symm.trans (inside.mp e).2⟩
    · intro i hi j hj k
      exact data.1 (i,j) (List.mem_toFinset.mp ((present p b).mpr ⟨hi,hj,k⟩))
  · have u := counting v q h
    have l := data.2
    change potential G w vs es f r es'.toFinset b Y ≤ _ at l
    let C := colors G f r vs es Y
    have lo : 1 ≤ size es'.toFinset C := card_pos.mpr (ne.image C)
    have v1 : (1:ℝ) ≤ size es'.toFinset C := by exact_mod_cast lo
    have v2 : (size es'.toFinset (colors G f r vs es (projection A)):ℝ) ≤
        (heads A).card + (1:ℝ) := by exact_mod_cast u
    have sn : 0 ≤ (b:ℝ) := by exact_mod_cast bn
    rw [potential,potential] at l
    dsimp only [C] at v1
    linarith only [l,read_bill p bn A,mul_le_mul_of_nonneg_right v1 sn,
      mul_le_mul_of_nonneg_right v2 sn]

/-- Expand zero class edges using a single lower-level support. -/
theorem realize (m : ∀ x, Reach G L x (f x))
    (P : Finset E) (r : V) (W : Finset V)
    (h : Reach (augment G f r) (record P W ∅ r) x y) : Reach G (L ∪ P) x y := by
  induction h with
  | refl => exact .refl
  | @tail u v _ e ih =>
    obtain ⟨i,l,g⟩ := e
    have me : i ∈ record P W ∅ r := of_decide_eq_true l
    rw [record,image_empty,union_empty,mem_union] at me
    apply ih.trans
    rcases me with t|t
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp t
      exact step (mem_union_right _ hi) g
    · obtain ⟨z,_,rfl⟩ := mem_image.mp t
      have x : Reach G (L ∪ P) z (f z) := reach_mono G subset_union_left (m z)
      change (z,f z) = (u,v) ∨ (z,f z) = (v,u) at g
      rcases g with g|g <;> cases g
      · exact x
      · exact backwards x

theorem restored (m : ∀ x, Reach G L x (f x)) (q : ∀ i, i ∈ es)
    (eq : colors G f r vs es P x = colors G f r vs es P y) :
    Reach G (L ∪ P) x y :=
  realize m P r vs.toFinset ((colors_iff q ..).mp eq)
end
end DD.Scale
