import RP.SF167.Fair
/-! Universal exposure of true edges in a routed demand family. The support
of the join is a set of physical IDs. Repeated names are separate coordinates. -/
namespace R67.Net
noncomputable section
open Finset

variable {V E D : Type} [DecidableEq E] [Fintype D] (g : Net V E D)
variable {P F Q : Finset E} {s : E → Mask D}

def support (F : Finset E) (s : E → Mask D) (a : Mask D) :=
  F.filter fun e => pair (s e) a ≠ 0

omit [DecidableEq E] in
theorem support_sub (F : Finset E) (s : E → Mask D) (a : Mask D) :
    support F s a ⊆ F := filter_subset _ _

omit [DecidableEq E] in
theorem support_join (h : g.Routing P F s) (a : Mask D) :
    g.realizes P (support F s a) a := by
  refine ⟨fun e => pair (s e) a,?_⟩
  intro l hl
  have eq : pair (g.sig l) a = ∑ e ∈ F, g.jump l e * pair (s e) a := by
    unfold pair
    simp only [h l hl, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  rw [eq]
  symm
  apply sum_subset (support_sub F s a)
  intro i hi hn
  have h0 : pair (s i) a = 0 := by
    by_contra hh
    exact hn (mem_filter.mpr ⟨hi,hh⟩)
  simp only [h0,mul_zero]

omit [Fintype D] in
theorem restrict_after (h : g.Routing P F s) (Q : Finset E) :
    g.Routing (P ∪ Q) (F \ Q) s := by
  intro l hl d
  obtain ⟨hp,hq⟩ := g.closed_union.mp hl
  rw [h l hp]
  symm
  apply sum_subset sdiff_subset
  intro i hi hn
  have hiq : i ∈ Q := by
    by_contra hh
    exact hn (mem_sdiff.mpr ⟨hi,hh⟩)
  simp [jump,hq _ hiq]

theorem join_mono {a : Mask D} (h : g.realizes P F a) (hq : F ⊆ Q) :
    g.realizes P Q a := by
  obtain ⟨r,hr⟩ := h
  refine ⟨fun i => if i ∈ F then r i else 0,?_⟩
  intro l hl
  rw [hr l hl]
  simp only [mul_ite,mul_zero,sum_ite_mem,inter_eq_right.mpr hq]

theorem from_empty {a : Mask D} (h : g.realizes ∅ F a) (P : Finset E) :
    g.realizes P (F \ P) a := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,?_⟩
  intro l hl
  rw [hr l (by simp [closed])]
  symm
  apply sum_subset sdiff_subset
  intro i hi hn
  have hiq : i ∈ P := by
    by_contra hh
    exact hn (mem_sdiff.mpr ⟨hi,hh⟩)
  simp [jump,hl _ hiq]

variable [DecidableEq D]

omit [DecidableEq E] in
theorem half_cost (hs : ∀ i ∈ F, s i ≠ 0) :
    (fair D).avg (fun a => g.bill (support F s a)) = (1/2)*g.bill F := by
  have he : ∀ a, g.bill (support F s a) = ∑ i ∈ F, g.cost i * oddVal (s i) a := by
    intro a
    unfold bill support
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    unfold oddVal oneBit
    by_cases hi : pair (s i) a = 0 <;> simp [hi]
  simp only [he]
  rw [Mass.sums,bill,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [Mass.scale,fair_row (hs i hi),mul_comm]

theorem residual_half (hs : ∀ i ∈ F, s i ≠ 0) (Q : Finset E) :
    (fair D).avg (fun a => g.bill (support F s a \ Q)) = (1/2)*g.bill (F \ Q) := by
  have he : ∀ a, support F s a \ Q = support (F \ Q) s a := by
    intro a
    ext i
    simp [support]
    tauto
  simp only [he]
  exact g.half_cost (fun i hi => hs i (mem_sdiff.mp hi).1)

theorem mean_union (hs : ∀ i ∈ F, s i ≠ 0) :
    (fair D).avg (fun a => (fair D).avg (fun b =>
      g.bill (support F s b \ support F s a))) = 1/4*g.bill F := by
  simp only [g.residual_half hs]
  rw [Mass.scale]
  have hc : ∀ a, g.bill (F \ support F s a) = g.bill F - g.bill (support F s a) :=
    fun a => eq_sub_of_add_eq (g.bill_diff (support_sub _ _ a))
  simp only [hc]
  rw [Mass.sub,Mass.const,g.half_cost hs]
  ring

end
end R67.Net
