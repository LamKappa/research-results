import RP.SF167.RoadCore
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}


def requestEdges (F : Finset E) : Net V E ↥F :=
  ⟨⟨g.data.vertices,g.data.idV,inferInstance,g.data.codeV,g.data.codeE⟩,
   g.ends,fun e => g.ends e,g.cost,g.nn⟩

theorem forest_size (hf : g.forest F) : F.card ≤ (g.vertices F).card := by
  let G := g.requestEdges F
  have hh : G.Minimal ∅ F := by
    constructor
    · rw [completes,empty_union]
      exact fun e => g.walk_edge e.property
    intro i hi hs
    have h1 := hs ⟨i,hi⟩
    rw [empty_union] at h1
    exact hf i hi h1
  have hblock : G.block ∅ = g.block ∅ := by
    funext v;ext x
    rw [G.in_block,g.in_block]
    rfl
  have he : G.hit ∅ F ⊆ (g.vertices F).image (g.block ∅) := by
    intro W hW
    rw [← hblock]
    rcases mem_union.mp hW with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (g.mem_vertices.mpr ⟨i,hi,Or.inl rfl⟩)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (g.mem_vertices.mpr ⟨i,hi,Or.inr rfl⟩)
  exact (G.hit_bound hh).trans ((card_le_card he).trans card_image_le)

def incidenceCount (X : Finset V) (e : E) :=
  (if (g.ends e).1 ∈ X then (1:ℕ) else 0)+(if (g.ends e).2 ∈ X then 1 else 0)

def incidenceAt (F : Finset E) (x : V) := F.filter (fun e => g.edgeEnd e x)

omit [Fintype V] [DecidableEq V] in
theorem forest_neq (hf : g.forest F) (hi : i ∈ F) : (g.ends i).1 ≠ (g.ends i).2 :=
  fun he => hf _ hi (by rw [he];exact g.walk_self _ _)

omit [Fintype V] in
theorem lonely (hf : g.forest F) (hc : g.coversEdges F B)
    (hx : x ∈ g.vertices F) (hn : x ∉ B) :
    2 ≤ (g.incidenceAt F x).card := by
  by_contra! h
  obtain ⟨i,hi,hx⟩ := g.mem_vertices.mp hx
  have hi' : i ∈ g.incidenceAt F x := mem_filter.mpr ⟨hi,hx⟩
  have eq (e) (he : e ∈ F) (hj : g.edgeEnd e x) : e=i :=
    card_le_one.mp (by omega : (g.incidenceAt F x).card ≤ 1) e
      (mem_filter.mpr ⟨he,hj⟩) _ hi'
  have hl : g.closed (F.erase i) (tag {x}) := by
    intro e he
    obtain ⟨h1,h2⟩ := mem_erase.mp he
    have h3 : (g.ends e).1 ≠ x := fun hh => h1 (eq e h2 (.inl hh.symm))
    have h4 : (g.ends e).2 ≠ x := fun hh => h1 (eq e h2 (.inr hh.symm))
    simp [tag,h3,h4]
  have hj : g.jump (tag {x}) i ≠ 0 := by
    have he := g.forest_neq hf hi
    rcases hx with rfl|rfl <;> simp [tag,jump,he,he.symm]
  obtain ⟨⟨u,v⟩,hm⟩ := hc i hi
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hm
  obtain ⟨hu,hv⟩ := mem_product.mp h1
  have hu' : u≠x := fun he => hn (he ▸ hu)
  have hv' : v≠x := fun he => hn (he ▸ hv)
  exact ((g.test_path hf h2 hl hj).mp h3) (by simp [tag,hu',hv'])

omit [Fintype V] in
theorem incidence_sum_ends (hf : g.forest F) (S : Finset V) :
    ∑ x ∈ S, (g.incidenceAt F x).card = ∑ e ∈ F, g.incidenceCount S e := by
  have hh (x : V) : (g.incidenceAt F x).card = ∑ e ∈ F,
      ((if x = (g.ends e).1 then (1:ℕ) else 0)+(if x=(g.ends e).2 then 1 else 0)) := by
    rw [Finset.card_eq_sum_ones,incidenceAt,sum_filter]
    apply sum_congr rfl
    intro e he
    have hh := g.forest_neq hf he
    by_cases h1 : x=(g.ends e).1
    · simp [edgeEnd,h1,hh]
    by_cases h2 : x=(g.ends e).2 <;> simp [edgeEnd,h1,h2,hh.symm]
  rw [sum_congr rfl (fun x _ => hh x),sum_comm]
  simp [sum_add_distrib,incidenceCount]

end
end R67.Net
