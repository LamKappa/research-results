import RP.SF167.Vouchers
namespace R67.Net
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype D] [DecidableEq R]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {m : R → ℚ}
    {part : R → Finset E} {lead : Finset V → Mask D}
    {hist : History E} {K : Mask D → Finset R} {l r : Mask D → Mask D}
    {key : Mask D → D} {x : R → Mask D → ℚ}
    {L C : Finset (Mask D)} {i : R} {j z : Mask D}

namespace Receipts
variable (h : g.GeneralRows P F s Z A U T part m lead K l r)
    (a : g.Receipts P F s Z A U T part K l r hist key x)
    {B H : Finset R}


def settled (w : R → Mask D) (C : Finset (Mask D)) (l r : Mask D → Mask D)
    (K : Mask D → Finset R) (i : R) := i ∈ K (w i) ∧ touched C l r (w i)
def prepaidRows (w : R → Mask D) (C : Finset (Mask D)) (l r : Mask D → Mask D)
    (K : Mask D → Finset R) (H B : Finset R) :=
  C ∪ H.image w ∪ (B.filter (settled w C l r K)).image w

include h a in
omit [DecidableEq R] in
theorem twoDescriptions (hh : H ⊆ U) (hb : B ⊆ T) (L : Finset (Mask D)) :
    let C := checks A x L
    let w := g.word Z
    let X := rows id (prepaidRows w C l r K H B)
    rows s (zone F s X) = X := by
  intro C w X
  let G := zone F s X
  have hc (z) (hz : z ∈ C) : z ∈ X :=
    row_mem id (mem_union_left _ (mem_union_left _ hz))
  have hp {e} (he : e ∈ F) (hv : s e ∈ X) : s e ∈ rows s G :=
    row_mem s (zone_in.mpr ⟨he,hv⟩)
  have hr (z) (hz : z ∈ C) : z ∈ rows s G := by
    obtain ⟨i,hi,hi'⟩ := (mem_filter.mp hz).2
    obtain ⟨e,he,_,rfl⟩ := (a.direct i hi z hi').2
    exact hp he (hc _ hz)
  refine le_antisymm (rows_le.mpr fun e he => (zone_in.mp he).2) ?_
  apply rows_le.mpr
  intro z hz
  change z ∈ rows s G
  have hv : z ∈ X := row_mem id hz
  rcases mem_union.mp hz with h₁|h₁
  · rcases mem_union.mp h₁ with h₂|h₂
    · exact hr z h₂
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h₂
    obtain ⟨e,he,_,he'⟩ := h.single i (hh hi)
    change s e = w i at he'
    rw [← he'] at hv ⊢
    exact hp he hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
  obtain ⟨hi',hk,ht⟩ := mem_filter.mp hi
  let j := w i
  have hj : l j + r j = j := h.split j ⟨i,hk⟩
  have hs (v : Mask D) (hv' : v ∈ ({l j,r j} : Finset (Mask D))) (hX : v ∈ X) :
      v ∈ rows s G := by
    obtain ⟨e,he,he'⟩ := (a.pairs j i hk).2.1 v hv'
    rw [←he'] at hX ⊢
    exact hp (h.cn.real i (hb hi') e he).1 hX
  change j ∈ X at hv
  change j ∈ rows s G
  rw [←hj] at hv ⊢
  rcases ht with hx|hx
  · exact Submodule.add_mem _ (hr _ hx) (hs _ (by simp)
      ((Submodule.add_mem_iff_right _ (hc (l j) hx)).mp hv))
  exact Submodule.add_mem _ (hs _ (by simp)
     ((Submodule.add_mem_iff_left _ (hc (r j) hx)).mp hv)) (hr _ hx)

include h a in
theorem prepaid (hh : H ⊆ U) (hb : B ⊆ T)
    (hL : ∀ i ∈ B ∪ H, g.word Z i ∈ L)
    (shown : ∀ i ∈ A,g.word Z i ∈ g.labels P hist) :
    let P₁ := prepaidRows (g.word Z) (checks A x L) l r K H B
    P₁ ⊆ L ∧ P₁ ⊆ g.labels P hist := by
  intro P₁
  have hs : P₁ ⊆ L ∩ g.labels P hist := by
    intro v hv
    rcases mem_union.mp hv with h₁|h₁
    · rcases mem_union.mp h₁ with h₂|h₂
      · obtain ⟨hl,i,hi,hx⟩ := mem_filter.mp h₂
        exact mem_inter.mpr ⟨hl,(a.direct i hi v hx).1⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h₂
      exact mem_inter.mpr ⟨hL i (mem_union_right _ hi),shown i (h.su (hh hi))⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
    have hi' := (mem_filter.mp hi).1
    exact mem_inter.mpr ⟨hL i (mem_union_left _ hi'),shown i (h.st (hb hi'))⟩
  exact ⟨hs.trans inter_subset_left,hs.trans inter_subset_right⟩

include a in
theorem unraised
    (hg : ∀ z ∈ checks A x L,z ∈ rows s G)
    (hi : i ∈ alive B part G s) : boostRate (g.word Z) (checks A x L) l r K i ≤ 4/3 := by
  unfold boostRate
  split
  next h₀ =>
    obtain ⟨hk,ht⟩ := h₀
    let j := g.word Z i
    obtain ⟨z,hz,hc⟩ : ∃ z ∈ ({l j,r j} : Finset (Mask D)), z ∈ checks A x L := by
      rcases ht with hx|hx
      · exact ⟨_,mem_insert_self ..,hx⟩
      exact ⟨_,mem_insert_of_mem (mem_singleton_self _),hx⟩
    obtain ⟨e,he,he'⟩ := (a.pairs j i hk).2.1 z hz
    exact ((mem_filter.mp hi).2 e he (zero_class.mpr (he'.symm ▸ hg z hc))).elim
  exact le_rfl

end Receipts
end
end R67.Net
