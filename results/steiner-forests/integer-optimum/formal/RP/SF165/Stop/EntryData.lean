import RP.SF165.Stop.Entries

/-! Identities shared by the early, adaptive-recut and final offers. -/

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

omit h [QCode V] [DecidableEq V] [DecidableEq E] in
theorem support_sub (p : V → ℚ) (U : Finset V) :
    live U p ⊆ live univ p :=
  fun _ hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩

omit h [QCode V] [DecidableEq E] in
theorem support_eq (p : V → ℚ) (U : Finset V) : live U p = live univ p ∩ U := by
  ext v
  simp [live,and_comm]

omit [QCode V] in
theorem dormant (hu : U ∈ g.parts F) (hp : ¬ 0 < peak p U) :
    (sheet g F K p a w m U).support = ∅ ∧
    (sheet g F K p a w m U).tails (a U).j = ∅ ∧
    peak p U = 0 ∧ (a U).b p U = 0 ∧
    max 0 ((a U).above p U) = 0 ∧
    Body.baseline g (sheet g F K p a w m U) = 0 := by
  let c := sheet g F K p a w m U
  have hz := not_lt.mp hp
  have he := le_antisymm hz (peak_nn p U)
  have h₁ : c.p c.root = 0 := (h.root hu).2.trans he
  obtain ⟨hs,hw⟩ := Cut.Scan.inactive (h.frozen hu).sound h₁.le
  have hb := le_antisymm ((h.b_cap hu).trans hz) (h.b_nn hu)
  refine ⟨hs,?_,he,hb,?_,?_⟩
  · rw [Cut.Scan.tails,hs,erase_empty,erase_empty]
  · rw [Crown.above,hb]
    exact max_eq_left (sub_nonpos.mpr ((h.nn _).trans (le_max_right _ _)))
  rw [Body.baseline,Cut.loss,hw,h₁,add_zero,sub_zero]
  exact sub_self _

omit [QCode V] in
theorem cap_name (hu : U ∈ g.parts F) (hp : 0 < peak p U) :
    max 0 ((a U).above p U) =
      p (a U).j - Body.cap (sheet g F K p a w m U) (a U).j (a U).u := by
  let c := sheet g F K p a w m U
  have he : peak p (c.tails (a U).j) = (a U).c p U := by
    apply le_antisymm
    · apply peak_le (peak_nn _ _)
      intro v hv
      obtain ⟨hv₁,hv₂,hv₃⟩ := Cut.Scan.tail_iff.mp hv
      exact le_peak p (mem_erase.mpr ⟨hv₁,mem_erase.mpr ⟨hv₂,(mem_filter.mp hv₃).1⟩⟩)
    apply peak_le (peak_nn _ _)
    intro v hv
    by_cases hvp : 0 < p v
    · obtain ⟨hv₁,hv₂⟩ := mem_erase.mp hv
      obtain ⟨hv₃,hv₄⟩ := mem_erase.mp hv₂
      exact le_peak p (Cut.Scan.tail_iff.mpr ⟨hv₁,hv₃,mem_filter.mpr ⟨hv₄,hvp⟩⟩)
    exact (not_lt.mp hvp).trans (peak_nn _ _)
  obtain ⟨_,hj,hu',_⟩ := h.second_named hu hp
  have hb : (a U).c p U ≤ (a U).b p U :=
    peak_le (h.b_nn hu) fun _ hx => le_peak p (mem_erase.mp hx).2
  change max 0 _ = p (a U).j - max (peak p (c.tails (a U).j)) (p (a U).u)
  rw [he,hj,Crown.above,max_eq_right (sub_nonneg.mpr (max_le hb (le_peak p hu')))]

variable [Fintype E]

theorem tail_mass (hu : U ∈ g.parts F) :
    (row g N F K p a w m A₀ v₀ U).H p =
      (∑ v ∈ live U p, p v) - peak p U - (a U).b p U := by
  let c := sheet g F K p a w m U
  change (∑ v ∈ c.tails (a U).j, p v) = (∑ v ∈ c.support, p v) - _ - _
  by_cases hp : 0 < peak p U
  · have hc := h.crop hu hp
    have he : (∑ v ∈ c.support, p v) =
        p (a U).v + p (a U).j + ∑ v ∈ c.tails (a U).j, p v :=
      c.support_mass _ hc.visible hc.other
    rw [he,(h.root hu).2,(h.second_named hu hp).2.1]
    ring
  obtain ⟨hs,ht,h₁,h₂,_⟩ := h.dormant hu hp
  rw [ht,hs,h₁,h₂,sum_empty,sub_zero,sub_zero]

theorem offer_mass (hu : U ∈ g.parts F) :
    (row g N F K p a w m A₀ v₀ U).cut.amount =
      (∑ v ∈ live U p, p v) -
        ((row g N F K p a w m A₀ v₀ U).cost - (row g N F K p a w m A₀ v₀ U).loss) := by
  have hb : Body.baseline g (sheet g F K p a w m U) =
      (row g N F K p a w m A₀ v₀ U).cost - (row g N F K p a w m A₀ v₀ U).loss := by
    dsimp only [row,Body.baseline]
    rw [← (h.root hu).2]
    rfl
  rw [← hb]
  by_cases hp : 0 < peak p U
  · simp only [row,ite_eq_left hp]
    rfl
  obtain ⟨hs,_,_,_,_,hc⟩ := h.dormant hu hp
  change live U p = ∅ at hs
  simp only [row,ite_eq_right hp,nullOrder]
  rw [hs,hc,sum_empty,sub_zero]

end Field

end
end R65.Stop
