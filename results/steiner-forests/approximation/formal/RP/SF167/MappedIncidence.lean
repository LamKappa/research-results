import RP.SF167.ForestEnds
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}

variable {X : Type} [DecidableEq X] [Fintype X] {φ : V → X} {B₀ : Finset X}


omit [Fintype V] [DecidableEq E] in
theorem vertices_pair (he : i ∈ F) :
    (g.ends i).1 ∈ g.vertices F ∧ (g.ends i).2 ∈ g.vertices F :=
  ⟨g.mem_vertices.mpr ⟨i,he,.inl rfl⟩,g.mem_vertices.mpr ⟨i,he,.inr rfl⟩⟩

theorem marker_count (hf : g.forest F) (hc : g.coversEdges F B) :
    ∑ e ∈ F, g.incidenceCount B e ≤ 2*B.card := by
  let S := g.vertices F \ B
  have hh := g.forest_size hf
  have hu : (g.vertices F).card ≤ S.card+B.card :=
    (card_le_card (show g.vertices F ⊆ S ∪ B from by
      intro x hx
      by_cases h : x ∈ B
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))).trans (card_union_le _ _)
  have hl : 2*S.card ≤ ∑ e ∈ F, g.incidenceCount S e := by
    rw [← g.incidence_sum_ends hf,mul_comm]
    have he : S.card*2 = ∑ _x ∈ S, (2:ℕ) := by simp
    rw [he]
    exact sum_le_sum fun _ h => g.lonely hf hc (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have h1 : (∑ e ∈ F, g.incidenceCount B e)+(∑ e ∈ F, g.incidenceCount S e) = F.card*2 := by
    rw [← sum_add_distrib,show F.card*2 = ∑ _ ∈ F, 2 by simp]
    apply sum_congr rfl
    intro e he
    obtain ⟨h2,h3⟩ := g.vertices_pair he
    by_cases hh : (g.ends e).1 ∈ B <;> by_cases hk : (g.ends e).2 ∈ B <;>
      simp [S,incidenceCount,h2,h3,hh,hk]
  omega

def relabel (φ : V → X) : Net X E D :=
  let idx : QCode X := ⟨fun i => QCode.word (Fintype.equivFin X i),
    fun _ _ h => (Fintype.equivFin X).injective (QCode.sep h)⟩
  ⟨⟨inferInstance,inferInstance,g.data.names,idx,g.data.codeE⟩,
   fun e => (φ (g.ends e).1,φ (g.ends e).2),fun d => (φ (g.ask d).1,φ (g.ask d).2),
    g.cost,g.nn⟩

def contactsAt (F : Finset E) (φ : V → X) (U : Finset X) :=
  (g.vertices F).filter fun v => φ v ∈ U

omit [Fintype V] in
theorem contacts_bound (hf : (g.relabel φ).forest F) (hc : (g.relabel φ).coversEdges F B₀) :
    (g.contactsAt F φ B₀).card ≤ 2*B₀.card := by
  let L := F.filter fun e => φ (g.ends e).1 ∈ B₀
  let R := F.filter fun e => φ (g.ends e).2 ∈ B₀
  have hs : g.contactsAt F φ B₀ ⊆ L.image (fun e => (g.ends e).1) ∪
      R.image (fun e => (g.ends e).2) := by
    intro v hv
    obtain ⟨he,hm⟩ := mem_filter.mp hv
    obtain ⟨e,hi,hx⟩ := g.mem_vertices.mp he
    rcases hx with rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hm⟩))
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hm⟩))
  refine (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans ?_))
  refine le_trans ?_ ((g.relabel φ).marker_count hf hc)
  unfold L R
  rw [card_eq_sum_ones,card_eq_sum_ones,sum_filter,sum_filter,← sum_add_distrib]
  exact le_rfl


end
end R67.Net
