import RP.SF167.GraphTasks
import RP.SF167.RootShield
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

omit [Fintype V] [DecidableEq E] in
theorem owners_of (he : e ∈ F) :
    (g.ends e).1 ∈ g.vertices F ∧ (g.ends e).2 ∈ g.vertices F :=
  ⟨g.mem_vertices.mpr ⟨_,he,.inl rfl⟩,g.mem_vertices.mpr ⟨_,he,.inr rfl⟩⟩

omit [Fintype V] in
theorem stops_at (hw : g.walk (F ∪ G) x y) (hs : g.vertices F ⊆ U)
    (hn : ¬g.walk G x y) : g.connectedTo G U x := by
  obtain ⟨v,hv,h⟩ := g.stop_first (Q:=F) hw (mem_insert_self _ U)
    (fun _ he => ⟨mem_insert_of_mem (hs (g.owners_of he).1),mem_insert_of_mem (hs (g.owners_of he).2)⟩)
  have h1 := g.lift_walk h (show (F ∪ G) \ F ⊆ G from fun i hi =>
    (mem_union.mp (mem_sdiff.mp hi).1).resolve_left (mem_sdiff.mp hi).2)
  exact ⟨v,(mem_insert.mp hv).resolve_left (fun he => hn (he ▸ h1)),h1⟩

omit [Fintype V] in
theorem single_visit (hs : g.vertices F ⊆ U) (hi : g.independent G U)
    (hw : g.walk (F ∪ G) x y) (hx : x ∈ U) (hy : y ∈ U) : g.walk F x y := by
  apply g.walk_iff_cut.mpr
  intro l hl
  have hc : g.agrees G U l := fun _ hx _ hy h => congrArg l (hi _ hx _ hy h)
  obtain ⟨m,hm,h⟩ := g.extend_preserved hc
  have hf : g.closed F m := by
    intro i he
    rw [h _ (hs (g.owners_of he).1),h _ (hs (g.owners_of he).2)]
    exact hl _ he
  exact (h _ hx).symm.trans ((g.walk_const hw (g.closed_union.mpr ⟨hf,hm⟩)).trans (h _ hy))

omit [Fintype V] in
theorem graft_free (hf : g.forest F) (hs : g.vertices F ⊆ U) (hi : g.independent G U) :
    Disjoint F G := by
  apply disjoint_left.mpr
  intro e he h
  obtain ⟨h1,h2⟩ := g.owners_of he
  exact g.forest_neq hf he (hi _ (hs h1) _ (hs h2) (g.walk_edge h))

omit [Fintype V] in
theorem graft (hf : g.forest F) (hg : g.forest G)
    (hs : g.vertices F ⊆ U) (hi : g.independent G U) : g.forest (F ∪ G) := by
  intro e he hw
  rcases mem_union.mp he with h|h
  · have hk : (F ∪ G).erase e ⊆ F.erase e ∪ G := by
      intro i h'
      obtain ⟨h1,h2⟩ := mem_erase.mp h'
      exact mem_union.mpr ((mem_union.mp h2).imp_left fun he => mem_erase.mpr ⟨h1,he⟩)
    exact hf _ h (g.single_visit ((g.vertices_mono (erase_subset _ _)).trans hs) hi
      (g.lift_walk hw hk) (hs (g.owners_of h).1) (hs (g.owners_of h).2))
  have hk : (F ∪ G).erase e ⊆ F ∪ G.erase e := by
    intro i h'
    obtain ⟨h1,h2⟩ := mem_erase.mp h'
    exact mem_union.mpr ((mem_union.mp h2).imp_right fun he => mem_erase.mpr ⟨h1,he⟩)
  have hu := g.lift_walk hw hk
  obtain ⟨v,hv,hv'⟩ := g.stops_at hu hs (hg _ h)
  obtain ⟨u,hu,hu'⟩ := g.stops_at (g.walk_symm hu) hs (fun hn => hg _ h (g.walk_symm hn))
  have hnv := g.lift_walk hv' (erase_subset _ _)
  have hnu := g.lift_walk hu' (erase_subset _ _)
  have heq := hi _ hv _ hu (g.walk_trans (g.walk_symm hnv) (g.walk_trans (g.walk_edge h) hnu))
  exact hg _ h (g.walk_trans (heq ▸ hv') (g.walk_symm hu'))

end
end R67.Net
