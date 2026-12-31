import RP.SF165.Stop.EntryData

/-! The direct discharging on a vacant tree and the genuine recut
share a single fixed comparison class for the adaptive clock. -/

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


namespace Field
variable (h : Field g N F K p rank a t o w m)
include h

variable [Fintype E]

theorem row_valid (hu : U ∈ g.parts F) (hv : v₀ ∈ live univ p)
    (A₀ : Flow V Y₀) :
    (row g N F K p a w m A₀ v₀ U).Valid
      (Body.Good g N p A₀ (preference g F p a)) (live univ p) p := by
  let c := sheet g F K p a w m U
  let f := preference g F p a
  let j := (a U).j
  have hf : f.ordered c.p c.names := Cut.Preference.by_prize_valid _ _ _
  have hs : c.Sound := (h.frozen hu).sound
  have hl := Cut.Scan.paid hs hf (h.preferred hu) j
  have hsub : c.support ⊆ live univ p := support_sub _ _
  have htail : c.tails j ⊆ c.support :=
    fun _ hx => (Cut.Scan.tail_iff.mp hx).2.2
  have hc (v) (hv' : v ∈ c.tails j) :=
    Cut.Scan.credit_bounds hs f (mem_filter.mp (htail hv')).1
  obtain ⟨_,hn⟩ := h.cheap _ hu
  refine ⟨hn.nn,sub_nonneg.mpr (hl.trans (c.leaf_tail f j)),le_max_left _ _,?_,?_,
    htail.trans hsub,fun _ hx => (hc _ hx).1,fun _ hx => (hc _ hx).2,?_,?_,?_,?_⟩
  · change (if 0 < peak p U then (a U).v else v₀) ∈ _
    split
    next hp => exact hsub (h.crop hu hp).visible
    exact hv
  · change (if 0 < peak p U then j else v₀) ∈ _
    split
    next hp => exact hsub (mem_erase.mp (h.crop hu hp).other).2
    exact hv
  · dsimp only [row]
    split
    · exact hsub
    exact singleton_subset_iff.mpr hv
  · by_cases hp : 0 < peak p U
    · simp only [Line.H,row,ite_eq_left hp]
      rfl
    have he := (h.dormant hu hp).2.1
    simp only [Line.H,row,ite_eq_right hp,he,sum_empty,nullOrder]
  · intro y
    dsimp only [row]
    split
    · exact NetCost.available h.nn (Subset.refl c.support) g N A₀ y
    exact le_rfl
  rw [row_residual]
  by_cases hp : 0 < peak p U
  · simp only [row,ite_eq_left hp]
    exact ⟨c.lastLeaf f,(h.crop hu hp).splice A₀ hl⟩
  have he := (h.dormant hu hp).2.1
  have hd : c.residualPay f ≤ 0 := by
    change c.residualPay f ≤ ∑ v ∈ c.tails (a U).j, c.lastLeaf f v at hl
    rw [he,sum_empty] at hl
    exact hl
  simp only [row,ite_eq_right hp,he]
  exact ⟨_,null_splice _ hd⟩

end Field

end
end R65.Stop
