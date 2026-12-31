import RP.SF167.TrialReplay
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {P Q H K : Finset E} {h : History E}
variable {Z L K' U' : Finset (TrialID V E)} {i' : TrialID V E}


/-- Pending endpoints occupying the same old block all belong to one current
comparison group. Past members of the comparison need not remain pending. -/
def protects (P : Finset E) (Z : Finset (TrialID V E)) :=
  ∀ x, g.pending P x → ∀ y, g.pending P y → g.walk P x y → g.overlay.walk Z x y

def meeting (P Q : Finset E) (S : Finset V) (j : TrialID V E) : Prop :=
  j.isRight ∧ (g.overlay.ends j).1 ∈ S ∧ (g.overlay.ends j).2 ∈ S ∧
    (¬g.walk P (g.overlay.ends j).1 (g.overlay.ends j).2) ∧
      g.walk Q (g.overlay.ends j).1 (g.overlay.ends j).2

/-- A candidate list built by comparing the old partition before/after
a merger. This only needs a finite vertex set. -/
def links (P Q : Finset E) (S : Finset V) : Finset (TrialID V E) :=
  ((S ×ˢ S).map Function.Embedding.inr).filter (g.meeting P Q S)

omit [Fintype V] [DecidableEq V] in
theorem connecting_link (hx : x ∈ S) (hy : y ∈ S)
    (hne : ¬g.walk P x y) (hw : g.walk Q x y) :
    .inr (x,y) ∈ g.links P Q S := by
  refine mem_filter.mpr ⟨?_,rfl,hx,hy,hne,hw⟩
  exact mem_map.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

omit [Fintype V] in
theorem protect_next (ha : g.Leaders P S) (hp : P ⊆ Q)
    (hg : g.protects P Z) (hw : ∀ j ∈ g.links P Q S,
      g.overlay.walk (Z ∪ L) (g.overlay.ends j).1 (g.overlay.ends j).2) :
    g.protects Q (Z ∪ L) := by
  intro x hx y hy hxy
  have h1 := g.pending_down hp hx
  have h2 := g.pending_down hp hy
  obtain ⟨u,hu,hu'⟩ := ha.full _ h1
  obtain ⟨v,hv,hv'⟩ := ha.full _ h2
  have hux := hg _ h1 _ (ha.valid _ hu) hu'
  have hvy := hg _ h2 _ (ha.valid _ hv) hv'
  refine g.overlay.walk_trans (g.overlay.lift_walk hux subset_union_left)
    (g.overlay.walk_trans ?_ (g.overlay.walk_symm (g.overlay.lift_walk hvy subset_union_left)))
  by_cases h : g.walk P u v
  · exact g.overlay.lift_walk (hg _ (ha.valid _ hu) _ (ha.valid _ hv) h) subset_union_left
  have he := g.walk_trans (g.lift_walk (g.walk_symm hu') hp)
    (g.walk_trans hxy (g.lift_walk hv' hp))
  exact hw _ (g.connecting_link hu hv h he)

theorem few_groups (ha : g.Leaders P S) (hg : g.protects P Z)
    (hz : g.overlay.serves Z) : 2*g.overlay.spread Z S ≤ (g.active P).card := by
  rw [← g.leaders_card ha]
  apply g.overlay.groups_paired
  intro x hx
  obtain ⟨y,hy⟩ := ha.valid _ hx
  have hy' : g.pending P y := ⟨x,g.open_flip hy⟩
  obtain ⟨u,hu,hw⟩ := ha.full _ hy'
  have hne : x ≠ u := fun eq => hy.1 (eq.symm ▸ g.walk_symm hw)
  have he : g.overlay.walk Z x y := by
    obtain ⟨d,hd⟩ := hy.2
    have hf : g.overlay.walk Z (g.ask d).1 (g.ask d).2 := hz d
    rcases hd with he|he
    · simpa only [he] using hf
    · exact g.overlay.walk_symm (by simpa only [he] using hf)
  exact ⟨u,hu,hne,g.overlay.walk_trans he (hg _ hy' _ (ha.valid _ hu) hw)⟩

omit [Fintype V] in
theorem comparison_start (hc : g.completes P F) :
    g.overlay.serves (realIds V (P ∪ F)) ∧ g.protects P (realIds V (P ∪ F)) :=
  ⟨fun d => g.real_walk.mpr (hc d),
    fun _ _ _ _ h => g.real_walk.mpr (g.lift_walk h subset_union_left)⟩

end
end R67.Net
