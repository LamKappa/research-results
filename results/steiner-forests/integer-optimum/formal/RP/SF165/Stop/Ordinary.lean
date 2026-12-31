import RP.SF165.Stop.Local
import RP.SF165.Stop.Additions
import RP.SF165.Stop.OfferGain

/-! Single-tree comparison. A mixed old contact can be serviced at
its full scan credit. Restoring actual prices charges only IDs which
are retained in the chosen support. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v r : V} {p q d : V → ℚ} {w : E → ℚ} {a b t : ℚ}

namespace Body
open Cut Cut.Scan
variable {c : Scan V E} {f : Preference V} {n : ℕ}

theorem plain_request (h : Actual g N p c) (hf : f.ordered c.p c.names)
    (hm : M ⊆ c.support) :
    NetCost.Request (changed g c.w) c.edges c.support M ∅ p (c.credit f) := by
  refine ⟨h.forest,hm,?_⟩
  intro x hx y hy hne hpos hle _
  apply h.quote hf hne hpos hle
  intro v hv
  obtain ⟨hmv,h₁⟩ := mem_filter.mp ((mem_union.mp hv).resolve_left (notMem_empty _))
  have h₂ := (mem_filter.mp (hm hmv)).1
  exact ⟨h₂,h₁.trans (h.discounts h₂ f).2.2⟩

theorem head_price (h : Actual g N p c) :
    NetCost.rent g c.edges c.support p = p c.root := by
  have hs : c.support ⊆ c.names := live_sub _ _
  have hj : g.joins c.edges c.support := fun _ hx _ hy => h.tree _ (hs hx) _ (hs hy)
  rw [NetCost.joined hj h.pnn]
  have he : peak p c.names = p c.root := by
    rw [← h.price];exact peak_eq h.sound
  apply le_antisymm
  · rw [← he]
    exact peak_le (peak_nn _ _) fun _ hv => le_peak _ (hs hv)
  rcases (h.pnn c.root).eq_or_lt with hz|hu
  · exact hz.ge.trans (peak_nn _ _)
  exact le_peak _ (mem_filter.mpr ⟨h.sound.head,(congrFun h.price _).symm ▸ hu⟩)

theorem reprice (h : Actual g N p c) (hr : R ⊆ c.edges) :
    g.bill R - g.bill c.edges ≤
    (changed g c.w).bill R - (changed g c.w).bill c.edges :=
  restore hr h.bounds

theorem actual_allowed (h : Actual g N p c) (hf : f.ordered c.p c.names)
    (hm : M ⊆ c.support) :
    NetCost.Allows g N p M c.support
      (g.bill c.edges + p c.root - ∑ v ∈ M, c.credit f v) := by
  intro H X hx
  obtain ⟨R,hr⟩ := (plain_request h hf hm).inserted H hx
  refine ⟨R,hr.sub.trans h.legal,?_⟩
  have hpaid : NetCost.Funds c.support M p (c.credit f) p :=
    ⟨h.pnn,fun _ _ => le_rfl,fun _ hv => (h.discounts (mem_filter.mp (hm hv)).1 f).2.1⟩
  have hh := hr.rule p hpaid
  change (changed g c.w).bill R + NetCost.rent g (H ∪ R) (X ∪ c.support) p +
      (∑ v ∈ M, c.credit f v) ≤ (changed g c.w).bill c.edges +
      NetCost.rent g c.edges c.support p + NetCost.rent g H X p at hh
  rw [head_price h] at hh
  linarith only [hh,reprice h hr.sub]

variable [Fintype E] {Z₀ : Type} {A₀ : Flow V Z₀} {j : V}

theorem offer_direct (h : Actual g N p c) (hf : f.ordered c.p c.names)
    (ht : f.best c.names c.root) (hb : B ⊆ c.support)
    (he : ∀ v ∈ c.support, v ∉ B → v = c.root) (hT : ℚ) :
    Offer.Direct A₀ (NetCost.offer g N p A₀ c.support B
      (g.bill c.edges + p c.root) hT)
      (g.bill c.edges + p c.root - ∑ v ∈ c.support, c.credit f v) := by
  refine NetCost.direct (d:=c.credit f) hb ?_ (by linarith only) ?_
  · intro v hv hn
    rw [he v hv hn,root_credit h.sound hf ht,h.price]
  exact fun _ => actual_allowed h hf sdiff_subset

end Body

end
end R65.Stop
