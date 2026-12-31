import RP.SF165.Stop.Global
import RP.SF165.Stop.Entries

/-! Inequality (6) for the single table used by the three stopping
slices. Every edge enters at its original cost before the same loss
is deducted once. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}


variable [QCode V] {Y₀ : Type} {A₀ : Flow V Y₀} {v₀ : V}

variable [Fintype E]

def register (g : Net V E D) (N F K : Finset E) (p : V → ℚ) (a : Finset V → Crown V)
    (w : E → ℚ) (m : Mesh) (A₀ : Flow V Y₀) (v₀ : V) : Table V Y₀ (Finset V) where
  live := live univ p
  prize := p
  earlyCredit := Layer.credit g F K p a w m (preference g F p a)
  trees := g.parts F
  line := row g N F K p a w m A₀ v₀

namespace Field
variable (h : Field g N F K p rank a t o w m)
include h

theorem original_bill :
    (∑ U ∈ g.parts F, (row g N F K p a w m A₀ v₀ U).cost) = t + o.S1 := by
  change (∑ U ∈ g.parts F, (g.bill (g.partEdges F F U) + peak p U)) = _
  rw [sum_add_distrib,g.owned_bill,h.book,h.first]

theorem net_bill (U : Finset V) (hu : U ∈ g.parts F) :
    (row g N F K p a w m A₀ v₀ U).d - (row g N F K p a w m A₀ v₀ U).slack =
    (row g N F K p a w m A₀ v₀ U).cost - (row g N F K p a w m A₀ v₀ U).loss -
      (∑ v ∈ (sheet g F K p a w m U).support, (sheet g F K p a w m U).credit (preference g F p a) v) -
      (sheet g F K p a w m U).vacancyTime (preference g F p a) := by
  rw [row_residual,Cut.Scan.residualPay]
  apply congrArg (· - _)
  apply congrArg (· - _)
  change (∑ e ∈ g.partEdges F F U, w e) + p (a U).v =
    (∑ e ∈ g.partEdges F F U, g.cost e) + peak p U - Cut.loss g.cost w (g.partEdges F F U)
  rw [(h.root hu).2,Cut.loss]
  ring

theorem same_charge (hs : Shelter g F K p a) (A₀ : Flow V Y₀) (v₀ : V) :
    let q := register g N F K p a w m A₀ v₀
    q.D₁ t o ≤ q.D₂ - q.Δ + o.Ea/2 + o.H2 + o.H3 := by
  intro q
  have he := sum_congr rfl (h.net_bill (A₀:=A₀) (v₀:=v₀))
  simp only [sum_sub_distrib,h.original_bill] at he
  have hb := Layer.combined h hs
  dsimp only [q,Table.D₁,Table.D₂,Table.Δ,Table.L,register]
  linarith only [he,hb]

end Field

end
end R65.Stop
