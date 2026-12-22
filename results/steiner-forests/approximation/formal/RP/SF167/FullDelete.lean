import RP.SF167.Expansion
namespace R67.Net
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype D] [DecidableEq R]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {a b : R → E} {m : R → ℚ}
    {part : R → Finset E} {lead : Finset V → Mask D}
    {hist : History E} {f : Mask D → Finset (Mask D)}

namespace GeneralRows
variable {K : Mask D → Finset R} {l r : Mask D → Mask D}
    (h : g.GeneralRows P F s Z A U T part m lead K l r)
include h

variable {ι : Type} [Fintype ι]

/-- The (P4) payout is independent of which purchases are made and of
which columns collide. The residual is contained in parent material. -/
theorem expanded_actions [Nonempty D] [Nonempty E] (hf : g.Minimal P F) (hr : g.Routing P F s)
    (hf' : g.Extension P hist f)
    (shown : ∀ i ∈ A,g.word Z i ∈ g.labels P hist) :
    ∃ key : Mask D → D,
    (∀ j, j ≠ 0 → j (key j) ≠ 0 ∧ ∀ d, j d ≠ 0 →
       timeOn A (g.word Z) (duration Z) d ≤ timeOn A (g.word Z) (duration Z) (key j)) ∧
    ∀ (Q : Finset E) (masks : ι → Mask D) (L : Finset (Mask D)),
      (∀ i, g.realizes P Q (masks i)) →
      faithful (evalRows masks) (rows id (L.biUnion f)) →
      ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧
        g.bill H + (∑ j ∈ L, letterPay A U T (g.word Z) (duration Z) (fullRate s (g.word Z) part m f) key K j) ≤ g.bill F := by
  let w := g.word Z
  let y := duration Z
  obtain ⟨key,hkey⟩ := best_key A w y
  refine ⟨key,hkey,?_⟩
  intro Q masks L hq ha
  let n := fullRate s w part m f
  let S := reserveSet A T w y n key K L
  let u' := spare (counted U w L) w S key
  let t' := spare (counted T w L) w S key
  let Z₀ := (t' ∪ u').biUnion (fun i => f (w i))
  let G := F.filter (fun e => s e ∈ Z₀)
  have hy : ∀ i ∈ A, 0 ≤ y i := fun i _ => (Z i).pos.le
  have hs : ∀ j ∈ S, (K j).Nonempty := fun _ hj => reserve_pos h.st hy (fun j hj => (h.fullRate_bound f j hj).1) hj
  have hn : ∀ j, (K j).Nonempty → j (key j) ≠ 0 := fun j he => (hkey j (h.present he)).1
  have hsp : ∀ i ∈ S, l i + r i = i := fun _ hi => h.split _ (hs _ hi)
  have hu : u' ⊆ U := spare_subset.trans (filter_subset _ _)
  have ht : t' ⊆ T := spare_subset.trans (filter_subset _ _)
  have hz : t' ∪ u' ⊆ A := union_subset (ht.trans h.st) (hu.trans h.su)
  have hl' : ∀ j ∈ t' ∪ u', w j ∈ L := by
    intro j hj
    rcases mem_union.mp hj with hx|hx <;> exact (mem_filter.mp (mem_filter.mp hx).1).2
  have hl : Z₀ ⊆ L.biUnion f := by
    intro j hj
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    exact mem_biUnion.mpr ⟨_,hl' _ hi,hj⟩
  have hg : G ⊆ F := filter_subset ..
  have he : Hierarchy.Exposed g P hist (rows s G) := by
    apply visible_real
    intro j hj
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    exact hf'.kept _ (shown i (hz hi)) hj
  have hg' : ∀ j ∈ u',∃ e ∈ G, g.jump (Z j).cut e ≠ 0 := by
    intro j hj
    obtain ⟨e,he,h₁,h₂⟩ := h.single j (hu hj)
    exact ⟨e,mem_filter.mpr ⟨he,mem_biUnion.mpr
      ⟨j,mem_union_right _ hj,h₂.symm ▸ hf'.main (w j)⟩⟩,h₁⟩
  have hg0 : rows w t' ⊔ rows s G ≤ rows id Z₀ := by
    apply sup_le
    · exact rows_le.mpr fun j hj => row_mem id (mem_biUnion.mpr
        ⟨j,mem_union_left _ hj,hf'.main (w j)⟩)
    exact rows_le.mpr fun e he => row_mem id (mem_filter.mp he).2
  have hon : faithful (evalRows masks) (rows (fun i => l i+r i) S ⊔ (rows w t' ⊔ rows s G)) := by
    apply ha.sub
    refine sup_le ?_ (hg0.trans (rows_mono id hl))
    apply rows_le.mpr
    intro i hi
    rw [hsp _ hi]
    exact row_mem id (mem_biUnion.mpr ⟨i,(mem_filter.mp hi).1,hf'.main i⟩)
  have priv : ∀ i ∈ S, ∃ d, (l i+r i) d ≠ 0 ∧
      (∀ j ∈ S, j ≠ i → (l j+r j) d = 0) ∧
      ∀ x ∈ rows w t' ⊔ rows s G, x d = 0 := by
    intro i hi
    refine ⟨key i,?_,?_,?_⟩
    · rw [hsp _ hi]
      exact hn _ (hs _ hi)
    · intro j hj hne
      rw [hsp _ hj]
      exact two_winners h.st hy (fun j hj => (h.fullRate_bound f j hj).1) h.hit hn
        (fun x he => (hkey x (h.present he)).2) hj hi hne
    · have hw : rows id Z₀ ≤ (LinearMap.proj (R:=Bit) (φ:=fun _ : D => Bit) (key i)).ker := by
        apply rows_le.mpr
        intro j hj
        obtain ⟨u,hu',hj⟩ := mem_biUnion.mp hj
        apply hf'.support (w u) j hj
        rcases mem_union.mp hu' with h0|h0 <;> exact (mem_filter.mp h0).2 i hi
      exact fun _ hx => hw (hg0 hx)
  have hp := Tier.full_conflicts key K L h.su h.st h.dis hy
    (h.fullRate_bound f) hn h.exclusive
  have capped (j) (hj : j ∈ alive t' part G s) : n j ≤ Wide.bonus (m j) := by
    unfold n fullRate
    split
    next hv =>
      obtain ⟨e,he,hs⟩ := hv
      have h₀ := (mem_filter.mp hj).1
      have h₁ : e ∈ G := mem_filter.mpr ⟨(h.cn.real j (ht h₀) e he).1,
        mem_biUnion.mpr ⟨j,mem_union_left _ h₀,hs⟩⟩
      exact ((mem_filter.mp hj).2 _ he (zero_class.mpr (row_mem s h₁))).elim
    exact le_rfl
  obtain ⟨H,hsub,hcomp,hc⟩ := boost_invoice hf hr hq h.price (hu.trans h.su)
    (Disjoint.mono hu ht h.dis) hg' hg (h.cn.mono ht) (ht.trans h.st)
    he (fun j hj => shown j (h.st (ht hj))) n (fun j hj => (h.fullRate_bound f j (ht hj)).2) capped
    S l r K (fun i _ => (h.hit i).trans (filter_subset _ _)) (fun i _ => h.side i) priv hon
  refine ⟨H,hsub,hcomp,?_⟩
  change g.bill H + (∑ i ∈ u', y i) + (∑ i ∈ t', n i*y i)/4 +
    (∑ i ∈ S, ∑ j ∈ K i, y j) ≤ g.bill F at hc
  change (∑ j ∈ L, letterPay A U T w y n key K j) ≤ (∑ i ∈ u', y i) +
    (∑ i ∈ t', n i*y i)/4 + ∑ i ∈ S, ∑ j ∈ K i, y j at hp
  exact (add_le_add_right hp _).trans (by rw [← add_assoc,← add_assoc]; exact hc)

end GeneralRows
end
end R67.Net
