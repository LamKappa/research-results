import RP.SF85.VisibleBase
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}

variable {Q Q' : Finset (Finset V)} {D₀ : Finset D} {rowsF : E → Mask D}


def support (F : Finset E) (rowsF : E → Mask D) (D₀ : Finset D) :=
  F.filter fun e => ∃ d ∈ D₀, rowsF e d ≠ 0

omit [Fintype D] [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem support_sub (F : Finset E) (rowsF : E → Mask D) (D₀ : Finset D) :
    support F rowsF D₀ ⊆ F := filter_subset _ _

omit [Fintype D] [Fintype V] [DecidableEq V] in
theorem connected (hs : g.Routing P F rowsF) (hd : d ∈ D₀) :
    g.walk (P ∪ support F rowsF D₀) (g.ask d).1 (g.ask d).2 := by
  apply g.walk_iff_cut.mpr
  intro l hl
  obtain ⟨h1,h2⟩ := g.closed_union.mp hl
  apply sub_eq_zero.mp
  change g.sig l d = 0
  rw [hs _ h1]
  apply sum_eq_zero
  intro e he
  by_cases h0 : rowsF e d = 0
  · rw [h0,mul_zero]
  · rw [Net.jump,h2 _ (mem_filter.mpr ⟨he,d,hd,h0⟩),sub_self,zero_mul]

omit [Fintype D] [DecidableEq V] in
theorem ownership (hf : g.Minimal P F) (hs : g.Routing P F rowsF)
    (hD : ∀ d ∈ D₀, g.target P F d ∈ Q) (hi : i ∈ support F rowsF D₀) :
    g.owner P F i ∈ Q := by
  obtain ⟨he,d,hd,hn⟩ := mem_filter.mp hi
  rw [← g.owned hf hs he hn]
  exact hD _ hd

theorem common_point (hc : ActualClock g P F h Y T)
    (hq : Q ∈ zones g P F T s l) (hv : Q' ∈ zones g P F T s l)
    (hJ : J ∈ Q) (hJ' : J ∈ Q') : Q=Q' := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp hq
  obtain ⟨B,_,rfl⟩ := mem_image.mp hv
  exact (zone_eq hc hJ).symm.trans (zone_eq hc hJ')

end Era
end
end R85


