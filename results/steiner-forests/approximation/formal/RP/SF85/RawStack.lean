import RP.SF85.Rack
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable [Fintype E] {ι : Type} {Z Z₁ Z₂ : Finset ι}
   {r s vₜ : ι → V} {y₀ m : ι → ℚ} {D₀ D₁ R δ α β : ℚ} {i₀ j₀ : ι}

variable [DecidableEq ι] {y b₀ : ι → ℚ} {levels seen : Finset ℚ} {γ δ₀ κ ρ : ℚ}
  {root : Finset E} {X₀ : Finset V} {ℓ : ι → ℚ}

variable {q : Rack V E} {z₀ : Patch V E} {L₁ L₂ : Finset ℚ}
   {rise : ℚ → ℚ} {r₀ : ℕ}


structure Stack (root : Finset E) (X₀ : Finset V) (levels : Finset ℚ)
    (q : Rack V E) (D₀ R : ℚ) : Prop where
  control : ∀ s ⊆ levels,g.Guard (raw root s q) (postsAt X₀ s q) D₀ R
  free : ∀ t ∈ levels, Disjoint (q t).body (raw root (levels.erase t) q)

variable {g}

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem in_stage (h : t ∈ levels) : (q t).body ⊆ raw root levels q :=
  fun _ he => mem_raw.mpr (.inr ⟨t,h,he⟩)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem take_band {q : Rack V E} (_h : t ∉ levels) :
    raw root (insert t levels) q = raw root levels q ∪ (q t).body := by
  rw [raw,biUnion_insert,union_comm (q t).body,raw,union_assoc]

omit [Fintype V] [Fintype E] in
theorem stage_vertices (g : Net V E D) (F G : Finset E) :
    g.vertices (F ∪ G)=g.vertices F ∪ g.vertices G := by
  ext x
  simp only [mem_vertices,mem_union]
  grind

omit [Fintype V] [Fintype E] in
theorem stage_adding (ht : t ∈ levels) :
    g.stageSites root X₀ levels (patchIn q t z₀) =
       g.stageSites root X₀ levels q ∪ g.vertices z₀.body := by
  rw [stageSites,stageSites,sites,sites,patch_raw ht,stage_vertices,union_right_comm]

omit [Fintype V] [Fintype E] in
theorem stage_le : g.stageSites root X₀ levels q ⊆ g.stageSites root X₀ levels (patchIn q t z₀) := by
  by_cases h : t ∈ levels
  · rw [stage_adding h]; exact subset_union_left
  rw [stageSites,stageSites,raw_away h]

omit [Fintype V] [Fintype E] in
theorem high_fixed (q : Rack V E) (t : ℚ) (z₀ : Patch V E) :
    g.highSites root X₀ levels (patchIn q t z₀) t=g.highSites root X₀ levels q t := by
  rw [highSites,highSites,stageSites,stageSites,raw_away (by simp [aboveAt])]

omit [Fintype V] [Fintype E] in
theorem previous (ht : t ∈ levels) :
    g.stageSites root X₀ (atLeast levels t) q =
      g.highSites root X₀ levels q t ∪ g.vertices (q t).body := by
  have hs : atLeast levels t = insert t (aboveAt levels t) := by
    ext s
    simp only [atLeast,aboveAt,mem_filter,mem_insert]
    grind
  rw [hs,highSites,stageSites,stageSites,take_band (by simp [aboveAt]),sites,sites,stage_vertices,
    union_right_comm]

omit [Fintype V] [Fintype E] in
theorem Stack.extend (h : g.Stack root X₀ levels q D₀ R) (ht : t ∈ levels)
    (hs : g.Guard z₀.body z₀.marks D₀ R)
    (hi : g.independent z₀.body (g.stageSites root X₀ levels q))
    (hx : g.Faces z₀.body z₀.marks (g.stageSites root X₀ levels q) D₀) :
    g.Stack root X₀ levels (patchIn q t z₀) D₀ R := by
  have hd := g.graft_free (h.control levels (Subset.refl _)).forest subset_union_left hi
  constructor
  · intro S hS
    by_cases he : t ∈ S
    · rw [patch_raw he,patch_posts he]
      exact (h.control _ hS).append hs ((g.vertices_mono (raw_mono hS)).trans subset_union_left) hi hx
    rw [raw_away he,posts_away he]
    exact h.control _ hS
  intro u hu
  by_cases he : u=t
  · subst u
    rw [patch_here,raw_away (show t ∉ levels.erase t from notMem_erase _ _)]
    exact disjoint_union_left.mpr ⟨h.free _ ht,hd.symm.mono_right (raw_mono (erase_subset _ _))⟩
  rw [patch_else _ he,patch_raw (mem_erase.mpr ⟨Ne.symm he,ht⟩)]
  exact disjoint_union_right.mpr ⟨h.free _ hu,hd.mono_left (in_stage hu)⟩

end
end R85.Net

