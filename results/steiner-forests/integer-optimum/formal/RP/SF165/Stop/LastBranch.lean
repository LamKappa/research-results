import RP.SF165.Stop.Favour

/-! The ordered two-tier quotation holds as a pointwise attainable
increment, before the outer moment estimate. -/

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

variable {j : V} {Y₀ : Type} {A₀ : Flow V Y₀}

variable {u : V} {m : Shop V} {z : Y₀}

namespace Favor
variable (h : Favor g N c f m j u M)
include h

theorem deliver (hnew : c.root ∉ M)
    (hq : ∀ v, 0 ≤ q v) (hq' : ∀ v, q v ≤ m.prize v)
    (he : ∀ v ∈ c.support, q v = lowerTo c j u M v) :
    NetCost.Service m g N M q c.support
      (g.bill c.edges + m.prize c.root -
        (∑ v ∈ c.support ∩ M, bumped c f j v) -
        m.weight*(m.prize c.root - ceiling c j u M)) := by
  have hm : c.support ∩ M ⊆ c.support.erase c.root := by
    intro v hv
    obtain ⟨hv₁,hv₂⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨fun eq => hnew (eq ▸ hv₂),hv₁⟩
  refine enlarge (charge_branch h.act h.shop (permit h.act h.sorted h.second hm h.witnesses)
    ?_ hq hq' ?_ ?_ h.prices.1 ?_) inter_subset_right
  · intro v hv
    exact (bumped_bounds h.act.sound f j (mem_filter.mp (mem_inter.mp hv).1).1).2.trans_eq
      (congrFun h.act.price _)
  · intro v hv
    exact (he _ (mem_inter.mp hv).1).trans (h.kept (mem_inter.mp hv).1 (mem_inter.mp hv).2)
  · intro v hv
    rw [he _ hv,lowerTo,ite_eq_right hnew]
    exact min_le_right _ _
  intro v hv hlt
  rw [he _ hv] at hlt ⊢
  exact h.grantor hv hlt

theorem late (harrival : ∀ v ∈ c.support, v ∈ A₀.fresh z ↔ v ∉ M)
    (hq : ∀ v, 0 ≤ q v) (hq' : ∀ v, q v ≤ m.prize v)
    (he : ∀ v ∈ c.support, q v = lowerTo c j u M v) :
    NetCost.Service m g N M q c.support
      (A₀.late c.root j (c.tails j) m.prize (c.credit f)
        (g.bill c.edges + m.prize c.root) (m.prize c.root - m.prize j)
        (m.prize j - cap c j u) m.weight z) := by
  by_cases hr : c.root ∈ M
  · rw [tails,LastSlice.singles harrival h.top h.next hr]
    refine NetCost.no_discount h.shop.nn hq ?_ h.shop.low h.shop.high
    intro v hv
    rw [he _ hv,lowerTo,ite_eq_left hr,h.act.price]
  rw [tails,LastSlice.buy harrival h.top h.next hr]
  have hd := h.deliver hr hq hq' he
  unfold bumped ceiling at hd
  rw [h.act.price] at hd
  exact hd

end Favor

end Body

end
end R65.Stop
