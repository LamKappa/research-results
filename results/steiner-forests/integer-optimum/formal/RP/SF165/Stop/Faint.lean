import RP.SF165.Stop.Seeds
import RP.SF165.Stop.Scatter
import RP.SF165.Stop.Unoccupied

/-! A real owner contributes at most one grantor vacancy. All other
vacant nodes occupy distinct nonseed positions of the actual local
forest, even when several external directions share one vertex. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

namespace Layer

variable [QCode V] (h : Field g N F K p rank a t o w m)
include h

open Cut Cut.Scan

theorem vacant_at (hu : U ∈ g.parts F)
    (hx : x ∈ (sheet g F K p a w m U).shown n)
    (hv : pos ((sheet g F K p a w m U).shape n) x ∈
      (sheet g F K p a w m U).vacancy (preference g F p a) n) :
    p x ≤ m.time n ∧ (sheet g F K p a w m U).blank x n := by
  let c := sheet g F K p a w m U
  let f := preference g F p a
  have hh := (h.frozen hu).sound
  obtain ⟨hm,ht⟩ := shown_iff.mp hx
  have hr : c.root ∈ c.active n := live_iff.mpr ⟨hh.head,ht.trans_le (hh.prize _ hm).2.2⟩
  have hf := front hh (h.preferred hu) hr
  have hi := (pos_has (ordered hf.nested _) (top ..) hx).2
  have sub := true_shown hh n
  have rep := f.represents c.side (c.cuts n) (c.active n)
  have he := no_real hf.nested hf.live sub rep hv hi
  exact ⟨le_of_not_gt (fun h' => he (live_iff.mpr ⟨hm,h'⟩)),
    two_directions hf sub rep hv hi⟩

theorem reserved (hu : U ∈ g.parts F) (n : ℕ) :
    let c := sheet g F K p a w m U
    Disjoint (c.vacancy (preference g F p a) n)
      ((seeds g F K p a w m n ∩ U).image (pos (c.shape n))) := by
  intro c
  apply disjoint_left.mpr
  intro W hw hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hh,hU⟩ := mem_inter.mp hx
  obtain ⟨hp,hn⟩ := mem_filter.mp hh
  have he := port_display (a:=a) (w:=w) hu (mem_inter.mpr ⟨hp,hU⟩)
  exact hn ((blank_scope hu hU).mpr (vacant_at h hu he hw).2)

theorem refund_positions (hu : U ∈ g.parts F) (n : ℕ) :
    let c := sheet g F K p a w m U
    c.vacancy (preference g F p a) n ⊆
      ((ports g F K p m n ∩ U).image (pos (c.shape n))) ∪
        (if ownVac g F K p a w m n U then {pos (c.shape n) (a U).u} else ∅) := by
  intro c W hw
  have hh := (h.frozen hu).sound
  have hn := hh.nested.sub (show c.cuts n ⊆ c.edges from live_sub _ _)
  have ht := ordered hn (c.shown n)
  obtain ⟨x,hx,_⟩ := thin_node ht hw
  have hw₀ := (mem_filter.mp hw).1
  have hxv := within hw₀ hx.1
  have he := pos_at ht hw₀ hx
  have hxU : x ∈ U := (shown_iff.mp hxv).1
  by_cases hp : x ∈ ports g F K p m n
  · exact mem_union_left _ (mem_image.mpr ⟨x,mem_inter.mpr ⟨hp,hxU⟩,he⟩)
  have hnot := mt (port_scope hu hxU).mpr hp
  have hα := (shown_iff.mp hxv).2
  change m.time n < analysis g F K p a U x at hα
  have hd := (lt_max_iff.mp hα).resolve_left hnot
  have h₁ := vacant_at h hu hxv (he.symm ▸ hw)
  split at hd
  next hx' =>
    subst x
    have h₂ : ownVac g F K p a w m n U := ⟨⟨h₁.1,hd⟩,h₁.2⟩
    rw [ite_eq_left h₂]
    exact mem_union_right _ (mem_singleton.mpr he.symm)
  exact False.elim ((m.nonnegative _).not_gt hd)

theorem local_charge (hu : U ∈ g.parts F) (n : ℕ) :
    ((sheet g F K p a w m U).vacancy (preference g F p a) n).card +
      g.spread (merged g F K p a w m n) (seeds g F K p a w m n ∩ U) ≤
    g.spread (merged g F K p a w m n) (ports g F K p m n ∩ U) +
      (if ownVac g F K p a w m n U then 1 else 0) := by
  have hb := port_display (p:=p) (K:=K) (a:=a) (w:=w) (m:=m) (n:=n) hu
  have he : seeds g F K p a w m n ∩ U ⊆ ports g F K p m n ∩ U :=
    inter_subset_inter (filter_subset _ _) (Subset.refl _)
  rw [← count_positions h hu inter_subset_right (he.trans hb),
    ← count_positions h hu inter_subset_right hb,← card_union_of_disjoint (reserved h hu n)]
  have hx := (card_le_card
    (union_subset (refund_positions h hu n)
      ((image_mono _ he).trans subset_union_left))).trans (card_union_le _ _)
  by_cases hv : ownVac g F K p a w m n U <;> simpa [hv] using hx

end Layer

end
end R65.Stop
