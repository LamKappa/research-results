import RP.SF165.Stop.Setup
import RP.SF165.Stop.GateProof
import RP.SF165.Stop.LastBranch
import RP.SF165.Stop.Table

/-! One entry per owner, including inactive owners. A null recut has
one harmless index in the initial support so that the second-point
inequality has the same type on all rows. -/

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


namespace Cut.Scan

variable {c : Scan V E} {f : Preference V}

def residualPay (c : Scan V E) (f : Preference V) :=
  (∑ e ∈ c.edges, c.w e) + c.p c.root -
    (∑ v ∈ c.support, c.credit f v) - c.vacancyTime f

omit [QCode V] [Fintype V] in
theorem paid (h : c.Sound) (hf : f.ordered c.p c.names) (hb : f.best c.names c.root)
    (j : V) : c.residualPay f ≤ ∑ v ∈ c.tails j, c.lastLeaf f v := by
  unfold residualPay
  linarith only [census h hf hb j]

omit [QCode V] [Fintype V] in
theorem inactive (h : c.Sound) (hz : c.p c.root ≤ 0) :
    c.support = ∅ ∧ (∑ e ∈ c.edges, c.w e) = 0 := by
  have he : c.support = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨hm,hp⟩ := mem_filter.mp hv
    exact hp.not_ge (((h.prize _ hm).2.1.trans (h.prize _ hm).2.2).trans hz)
  refine ⟨he,sum_eq_zero fun e hh => le_antisymm (not_lt.mp ?_) (h.cost e hh)⟩
  intro hp
  have hi : e ∈ c.cuts 0 := mem_filter.mpr ⟨hh,hp⟩
  have hx := in_play h hi
  have hv := c.active_sub 0 hx
  rw [he] at hv
  exact notMem_empty _ hv

end Cut.Scan

def nullOrder (v : V) : Offer V Y₀ := ⟨{v},0,0,fun _ => 0⟩

omit [QCode V] [Fintype V] [DecidableEq V] in
theorem null_splice (Good : Offer V Y₀ → Prop) {d : ℚ} (hd : d ≤ 0) :
    Offer.Splice Good (nullOrder v) v ∅ p (fun _ => 0) d := by
  refine ⟨mem_singleton_self _,empty_subset _,sum_empty,by simpa using hd,?_⟩
  intro R hr
  have hr' : R = ∅ := Subset.antisymm hr (empty_subset R)
  refine ⟨Unit,∅,fun _ => nullOrder v,?_⟩
  simp [nullOrder,hr']

variable [Fintype E]

def row (g : Net V E D) (N F K : Finset E) (p : V → ℚ) (a : Finset V → Crown V)
    (w : E → ℚ) (m : Mesh) (A₀ : Flow V Y₀) (v₀ : V) (U : Finset V) : Line V Y₀ :=
  let c := sheet g F K p a w m U
  let f := preference g F p a
  let j := (a U).j
  let tails := c.tails j
  { v := if 0 < peak p U then (a U).v else v₀
    j := if 0 < peak p U then j else v₀
    tails := tails
    credit := c.credit f
    cost := g.bill c.edges + peak p U
    loss := Cut.loss g.cost w c.edges
    slack := (∑ v ∈ tails, c.credit f v) - c.residualPay f
    one := peak p U - (a U).b p U
    two := max 0 ((a U).above p U)
    cut := if 0 < peak p U then Body.rootOrder g N p A₀ c j c.support else nullOrder v₀ }

theorem row_residual :
    (row g N F K p a w m A₀ v₀ U).d - (row g N F K p a w m A₀ v₀ U).slack =
    (sheet g F K p a w m U).residualPay (preference g F p a) := sub_sub_cancel _ _

end
end R65.Stop
