import RP.SF165.Stop.Columns

/-! Compress several authorized discounts into one prescribed endpoint.
The reduced threshold is always a true prize. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [DecidableEq E]
    {g : Net V E D} {N F : Finset E} {L B S : Finset V} {x y : V}
    {p q : V → ℚ} {a b σ : ℚ}

namespace Shop
variable {m : Shop V} {w : Lot V E}

theorem one_pin (hm : m.Ok) (h : m.Valid g N w) (hs : w.1.2.Nonempty) :
    ∃ u ∈ m.origin, ∃ x ∈ m.origin, ∃ y ∈ m.origin,
      m.pinOK u (m.prize x) (m.prize y) ∧
      (∀ v ∈ w.1.2, g.walk w.1.1 u v ∧ m.fit u (m.prize x) (m.prize y) v) ∧
      m.fee (m.prize x) (m.prize y) ≤ m.fee w.2.1 w.2.2 := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image _ m.prize hs
  have hxo := hm.o (h.keys hx)
  by_cases hl : m.prize x ≤ w.2.2
  · refine ⟨x,hxo,x,hxo,x,hxo,⟨hm.nn _,le_rfl,.inl rfl⟩,?_,fee_mono hm (h.cap x hx) hl⟩
    intro v hv
    exact ⟨h.connected _ hx _ hv,hmax _ hv,fun ht => (ht.not_ge (hmax v hv)).elim⟩
  have htop := lt_of_not_ge hl
  obtain ⟨hallow,_,u₀,hu₀,_,hle₀,hw₀⟩ := h.grant x hx htop
  let A := m.origin.filter fun u => m.prize u ≤ w.2.2 ∧ g.walk w.1.1 x u
  obtain ⟨u,hu,hr⟩ := exists_max_image A m.priority
    ⟨u₀,mem_filter.mpr ⟨hu₀,hle₀,hw₀⟩⟩
  obtain ⟨hu',hle,hw⟩ := mem_filter.mp hu
  let B := m.origin.filter fun v => m.prize v ≤ w.2.2
  obtain ⟨y,hy,hb⟩ := exists_max_image B m.prize ⟨u,mem_filter.mpr ⟨hu',hle⟩⟩
  obtain ⟨hy',hle'⟩ := mem_filter.mp hy
  refine ⟨u,hu',x,hxo,y,hy',⟨hm.nn _,hle'.trans htop.le,
    .inr ⟨hallow,hu',hb _ (mem_filter.mpr ⟨hu',hle⟩)⟩⟩,?_,fee_mono hm (h.cap x hx) hle'⟩
  intro v hv
  have hvx := h.connected _ hx _ hv
  refine ⟨g.walk_trans (g.walk_symm hw) hvx,hmax _ hv,?_⟩
  intro hd
  have hbv : w.2.2 < m.prize v := by
    by_contra! hn
    exact hd.not_ge (hb _ (mem_filter.mpr ⟨hm.o (h.keys hv),hn⟩))
  obtain ⟨_,hf,z,hz,hrz,hz',hvz⟩ := h.grant v hv hbv
  exact ⟨hf,hrz.trans (hr _ (mem_filter.mpr ⟨hz,hz',g.walk_trans hvx hvz⟩))⟩

end Shop

end
end R65.Stop
