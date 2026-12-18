import RP.SF85.LightPorts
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


def nearby (U : Finset V) (x : V) (t : ℚ) :=
  ∃ u ∈ U,g.within x u t

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem nearby_in {g : Net V E D} (hw : g.nearby U x c) (hs : U ⊆ X)
    (hl : c ≤ d) : g.nearby X x d := by
  obtain ⟨u,hu,h⟩ := hw
  exact ⟨u,hs hu,h.mono hl⟩

theorem materialize (W : Finset (V × V)) :
    ∃ C, g.bill C ≤ g.fare W ∧ ∀ z ∈ W,g.walk univ z.1 z.2 →
      g.shortIn C z.1 z.2 (g.amount z) := by
  have he (z : V × V) : ∃ F, g.bill F ≤ g.amount z ∧ (g.walk univ z.1 z.2 → g.walk F z.1 z.2) := by
    by_cases h : g.walk univ z.1 z.2
    · obtain ⟨F,hf,hc⟩ := g.metric_route h
      exact ⟨F,hc,fun _ => hf⟩
    exact ⟨∅,g.bill_empty.trans_le (g.metric_nn ..),fun h' => (h h').elim⟩
  choose F hf hh using he
  exact ⟨_,(g.bill_family W F).trans (sum_le_sum fun z _ => hf z),fun z hz h =>
    ⟨F z,subset_biUnion_of_mem _ hz,hh z h,hf _⟩⟩

theorem light_plan [Nonempty V] (hD : 1 ≤ D₀)
    (hw : ∀ i ∈ Z,g.connectedTo H U (r i))
    (hc : ∀ i ∈ Z,g.nearby U (r i) (m i)) :
    ∃ K,D₀*g.bill K ≤ g.bill H ∧
      ∀ i ∈ Z, g.nearRoot (H ∪ K) U (r i) (factor D₀*m i) := by
  obtain ⟨W,h⟩ := g.hang hD hw hc
  obtain ⟨K,hk,he⟩ := g.materialize W
  refine ⟨K,(mul_le_mul_of_nonneg_left hk (zero_le_one.trans hD)).trans h.cost,?_⟩
  intro i hi
  obtain ⟨u,hu,v,hv,h₁,h₂⟩ := h.traces i hi
  have h3 := he (v,u) h₁ h₂
  exact ⟨u,hu,((hv.more subset_union_left).trans (h3.more subset_union_right)).mono
    (sub_add_cancel _ _).le⟩

def internal (U : Finset V) (e : E) (α : ℚ) :=
  g.nearby U (g.ends e).1 α ∧ g.nearby U (g.ends e).2 α

def shell (H : Finset E) (U : Finset V) (α β : ℚ) :=
  H.filter fun e => ¬g.internal U e α ∧ g.internal U e β

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem shell_disjoint {α' β' : ℚ} (hh : β ≤ α') :
    Disjoint (g.shell H U α β) (g.shell H U α' β') := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2.2
  exact (mem_filter.mp hj).2.1 ⟨nearby_in h1 (Subset.refl _) hh,nearby_in h2 (Subset.refl _) hh⟩

omit [DecidableEq V] [Fintype E] in
theorem deploy_shell (hh : g.nearRoot H U x β) (ha : 0 ≤ α) :
    ∃ F, g.bill F ≤ α ∧ g.connectedTo (g.shell H U α β ∪ F) U x := by
  obtain ⟨u,hu,G,hg,hw,hc⟩ := hh
  obtain ⟨C,hs,hf,h⟩ := g.forestify G
  have hx := h _ _ hw
  let L := g.path C x u
  let X := univ.filter fun v => g.nearby U v α
  have hu' : u ∈ X := mem_filter.mpr ⟨mem_univ _,u,hu,(g.within_self u).mono ha⟩
  let Q := L.filter fun i => g.internal U i α
  obtain ⟨z,hz,hz'⟩ := g.stop_first (Q:=Q) (g.path_walk hf hx) hu' (fun _ h' =>
    ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h').2.1⟩,
     mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h').2.2⟩⟩)
  obtain ⟨v,hv,F,hw',hc'⟩ := (mem_filter.mp hz).2
  refine ⟨F,hc',v,hv,g.walk_trans (g.lift_walk hz' ?_) (g.lift_walk hw' subset_union_right)⟩
  intro e he
  obtain ⟨he,hne⟩ := mem_sdiff.mp he
  have he' := g.path_contact hf hx he
  have hL := g.path_sub C x u
  have hb := (g.bill_mono (hL.trans hs)).trans hc
  exact mem_union_left _ (mem_filter.mpr ⟨hg (hs (hL he)),
    fun h => hne (mem_filter.mpr ⟨he,h⟩),⟨u,hu,L,
      g.walk_trans he'.1 (g.path_walk hf hx),hb⟩,
    ⟨u,hu,L,g.walk_trans he'.2 (g.path_walk hf hx),hb⟩⟩)

end
end R85.Net

