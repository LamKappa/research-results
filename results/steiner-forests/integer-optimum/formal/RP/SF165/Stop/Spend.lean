import RP.SF165.Stop.Certified

/-! Before discounts are authorized the two applicable offers use
only the original price cap. In the recut interval the hidden choices
are inserted consecutively against all old contacts. -/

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

variable [Fintype E] {M : Finset V} {y₀ : Y₀}


omit h [Fintype E] [QCode V] in
theorem support_union (g : Net V E D) (F : Finset E) (p : V → ℚ) :
    (g.parts F).biUnion (fun U => live U p) = live univ p := by
  ext v
  constructor
  · intro hv
    obtain ⟨_,_,hv'⟩ := mem_biUnion.mp hv
    exact support_sub _ _ hv'
  intro hv
  exact mem_biUnion.mpr ⟨g.block F v,g.mem_parts F v,
    mem_filter.mpr ⟨g.block_self _ _,(mem_filter.mp hv).2⟩⟩

theorem spend_early (hm : M ⊆ live univ p) (he : A₀.fresh y₀ = live univ p \ M) :
    NetCost.Allows g N p M (live univ p) ((register g N F K p a w m A₀ v₀).base A₀ t o y₀) := by
  have hh : NetCost.old A₀ (live univ p) (live univ p) y₀ = M := by
    rw [NetCost.old,NetCost.new,he,inter_eq_right.mpr sdiff_subset,
      sdiff_sdiff_right_self]
    exact inter_eq_right.mpr hm
  dsimp only [register,Table.base,Flow.early]
  rw [← NetCost.exact_old A₀ y₀ (Subset.refl _) (fun _ hv hn => (hn hv).elim),hh]
  exact Layer.early_cost h (Cut.Preference.by_prize_valid _ _ _) hm

theorem spend_piece (hu : U ∈ g.parts F) (he : A₀.fresh y₀ = live univ p \ M) :
    NetCost.Allows g N p M (live U p)
      (A₀.alone p (live U p) y₀ - (row g N F K p a w m A₀ v₀ U).cut.gain y₀) := by
  by_cases hp : 0 < peak p U
  · have hold : NetCost.old A₀ (live U p) (live U p) y₀ ⊆ M := by
      intro v hv
      obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
      by_contra hm
      apply hn
      rw [NetCost.new,he]
      exact mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨support_sub _ _ hv,hm⟩⟩
    simp only [row,ite_eq_left hp,Body.rootOrder,NetCost.offer,NetCost.credit]
    change NetCost.Allows g N p M (live U p)
      (A₀.alone p (live U p) y₀ - (A₀.alone p (live U p) y₀ -
        NetCost.increment g N p (NetCost.old A₀ (live U p) (live U p) y₀) (live U p)))
    rw [sub_sub_cancel]
    exact (NetCost.accomplished _ _ _ _ _).prior hold
  have hz : live U p = ∅ := (h.dormant hu hp).1
  have hr := NetCost.singletons g N h.nn M (live U p)
  simpa [row,hp,nullOrder,hz,Flow.alone] using hr

theorem spend_middle (he : A₀.fresh y₀ = live univ p \ M) :
    NetCost.Allows g N p M (live univ p) ((register g N F K p a w m A₀ v₀).middle A₀ y₀) := by
  have hh := NetCost.Allows.family (g.parts F) (fun U => live U p)
    (fun U => A₀.alone p (live U p) y₀ - (row g N F K p a w m A₀ v₀ U).cut.gain y₀)
    (fun _ hu => h.spend_piece hu he)
  rw [support_union,sum_sub_distrib] at hh
  simp only [Flow.alone,support_sum] at hh
  exact hh

end Field

end
end R65.Stop
