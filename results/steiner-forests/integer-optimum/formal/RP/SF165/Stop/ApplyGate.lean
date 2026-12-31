import RP.SF165.Stop.Gate
import RP.SF165.Stop.Additions
import RP.SF165.Stop.Service
import RP.SF165.Stop.Ordinary

/-! Simultaneous physical insertion at two fee caps. Every discount
that survives the comparison has a real path all the way to its named
authorizing point. -/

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

variable {j : V} {m : Shop V}

theorem charge_branch (h : Actual g N m.prize c) (hi : m.Ok)
    (hz : NetCost.Request (changed g c.w) c.edges c.support M A m.prize d)
    (hp : ∀ v ∈ M, d v ≤ m.prize v)
    (hq : ∀ v, 0 ≤ q v) (hq' : ∀ v, q v ≤ m.prize v)
    (ho : ∀ v ∈ M, q v = m.prize v)
    (ha : ∀ v ∈ c.support, q v ≤ b) (hb : 0 ≤ b)
    (hl : ∀ v ∈ c.support, q v < m.prize v → v ∈ A ∧ m.allow = true ∧ v ∈ m.fresh ∧
      ∃ u ∈ m.origin, m.priority v ≤ m.priority u ∧ m.prize u ≤ q v ∧
      u ∈ A ∧ g.walk c.edges v u) :
    NetCost.Service m g N M q c.support
      ((g.bill c.edges + m.prize c.root) - (∑ v ∈ M, d v) -
        m.weight * (m.prize c.root - b)) := by
  intro H X hX
  obtain ⟨R,hr⟩ := hz.inserted H hX
  refine ⟨R,hr.sub.trans h.legal,?_,?_⟩
  · intro v hv hqv
    obtain ⟨hh,h₁,h₂,u,hu,h₃,h₄,h₅,h₆⟩ := hl _ hv hqv
    exact ⟨h₁,h₂,u,hu,h₃,h₄,hr.access v hh u h₅ h₆⟩
  have h₁ : NetCost.Funds c.support M m.prize d m.prize :=
    ⟨hi.nn,fun _ _ => le_rfl,hp⟩
  have h₂ : NetCost.Funds c.support M m.prize d q :=
    ⟨hq,fun _ _ => hq' _,fun _ hv => (hp _ hv).trans_eq (ho _ hv).symm⟩
  have hfull := hr.rule _ h₁
  have hdown := hr.rule _ h₂
  have hub : NetCost.rent g c.edges c.support q ≤ b := by
    have hj : g.joins c.edges c.support :=
      fun _ hx _ hy => h.tree _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
    rw [NetCost.joined hj hq]
    exact peak_le hb ha
  have hfull' : g.bill R + NetCost.rent g (H ∪ R) (X ∪ c.support) m.prize +
      (∑ v ∈ M, d v) ≤ g.bill c.edges + m.prize c.root + NetCost.rent g H X m.prize := by
    change (changed g c.w).bill R + NetCost.rent g (H ∪ R) (X ∪ c.support) m.prize +
      (∑ v ∈ M, d v) ≤ (changed g c.w).bill c.edges + NetCost.rent g c.edges c.support m.prize +
        NetCost.rent g H X m.prize at hfull
    rw [head_price h] at hfull
    linarith only [reprice h hr.sub,hfull]
  have hdown' : g.bill R + NetCost.rent g (H ∪ R) (X ∪ c.support) q +
      (∑ v ∈ M, d v) ≤ g.bill c.edges + b + NetCost.rent g H X q := by
    change (changed g c.w).bill R + NetCost.rent g (H ∪ R) (X ∪ c.support) q +
      (∑ v ∈ M, d v) ≤ (changed g c.w).bill c.edges + NetCost.rent g c.edges c.support q +
        NetCost.rent g H X q at hdown
    linarith only [reprice h hr.sub,hdown,hub]
  unfold NetCost.mixed
  linarith only [mul_le_mul_of_nonneg_left hfull' (sub_nonneg.mpr hi.high),
    mul_le_mul_of_nonneg_left hdown' hi.low]

theorem enlarge {M B : Finset V} (h : NetCost.Service m g N M q S a)
    (hm : M ⊆ B) : NetCost.Service m g N B q S a :=
  fun H X hx => h H X (hm.trans hx)

end Body

end
end R65.Stop
