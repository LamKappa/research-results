import RP.SF167.VoucherSpace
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

def deletedCharge (g : Net V E D) (Z : R → Stamp V) (G : Finset E) (i : R) :=
  ∑ e ∈ G, g.charge (Z i) e

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D] [DecidableEq R] in
theorem charge_rows (hg : g.Funded P Z A) (G : Finset E) :
    ∑ i ∈ A, g.deletedCharge Z G i ≤ g.bill G := by
  unfold deletedCharge
  rw [sum_comm]
  exact sum_le_sum fun e _ => hg.price e

omit [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq R] in
theorem distinct_charges {H : Finset (Mask D)}
    (hc : ∀ j ∈ H, ∃ e ∈ G, g.jump (Z i).cut e ≠ 0 ∧ s e = j) :
    (H.card : ℚ) * (Z i).len ≤ g.deletedCharge Z G i := by
  let B := G.filter fun e => g.jump (Z i).cut e ≠ 0
  have hs : H ⊆ B.image s := by
    intro j hj
    obtain ⟨e,he,h₁,h₂⟩ := hc _ hj
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨he,h₁⟩,h₂⟩
  have ht : H.card ≤ B.card := (card_le_card hs).trans card_image_le
  have hb : (∑ e ∈ B,g.charge (Z i) e) = B.card * (Z i).len := by
    have he := sum_congr (s₁:=B) (s₂:=B) rfl fun e (he : e ∈ B) =>
      g.charge_eq (z:=Z i) (mem_filter.mp he).2
    rw [he,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (Z i).pos.le).trans ?_
  rw [←hb]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => g.charge_nn ..

namespace Receipts
variable (h : g.GeneralRows P F s Z A U T part m lead K l r)
    (a : g.Receipts P F s Z A U T part K l r hist key x)
    {B H : Finset R}

include a in
omit [DecidableEq R] in
theorem pay_hits (hi : i ∈ A) (hg : ∀ e ∈ F, s e ∈ checks A x L → e ∈ G)
    (b : ℚ) (bound : ∀ z, x i z ≤ b) :
    ∃ n : ℕ, (∑ j ∈ L, x i j) ≤ n*b ∧ (n : ℚ)*(Z i).len ≤ g.deletedCharge Z G i := by
  let S := L.filter fun j => 0 < x i j
  have he : ∑ j ∈ S,x i j = ∑ j ∈ L,x i j := by
    apply sum_subset (filter_subset ..)
    intro z hz hn
    exact le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hz,h⟩)) (a.nn i hi z)
  rw [←he]
  refine ⟨S.card,?_,distinct_charges (s:=s) ?_⟩
  · exact (sum_le_sum (s:=S) (fun z _ => bound z)).trans_eq (by rw [sum_const,nsmul_eq_mul])
  intro z hz
  obtain ⟨hl,he'⟩ := mem_filter.mp hz
  obtain ⟨e,he,hg',rfl⟩ := (a.direct i hi _ he').2
  exact ⟨_,hg _ he (mem_filter.mpr ⟨hl,i,hi,he'⟩),hg',rfl⟩

include a in
omit [DecidableEq R] in
theorem pay_only (hi : i ∈ A) (hg : ∀ e ∈ F, s e ∈ checks A x L → e ∈ G) :
    (∑ j ∈ L,x i j) ≤ g.deletedCharge Z G i := by
  obtain ⟨_,h₁,h₂⟩ := a.pay_hits hi hg _ (a.top i hi)
  exact h₁.trans h₂

include h a in
theorem pay_shared (hi : i ∈ T) (hg : ∀ e ∈ F,s e ∈ checks A x L → e ∈ G)
    (hit : (Z i).len ≤ g.deletedCharge Z G i)
    (double : settled (g.word Z) (checks A x L) l r K i →
      2*(Z i).len ≤ g.deletedCharge Z G i) :
    (∑ j ∈ L,x i j) + boostRate (g.word Z) (checks A x L) l r K i*(Z i).len/4 ≤
      g.deletedCharge Z G i := by
  let w := g.word Z
  let C := checks A x L
  have ht := (Z i).pos.le
  unfold boostRate
  split
  next h₂ =>
    have hp := (a.pairs _ i h₂.1).2.2.1 L
    linarith only [hp,double h₂]
  next h₁ =>
    by_cases hc : i ∈ K (w i)
    · have hx : ∑ j ∈ L,x i j=0 := by
        apply sum_eq_zero
        intro j hj
        apply le_antisymm _ (a.nn _ (h.st hi) _)
        apply le_of_not_gt
        intro hp
        have hc' : j ∈ C := mem_filter.mpr ⟨hj,i,h.st hi,hp⟩
        have he := (a.pairs _ i hc).2.2.2 j hp
        exact h₁ ⟨hc, he.elim (fun he => Or.inl (he ▸ hc')) (fun he => Or.inr (he ▸ hc'))⟩
      rw [hx]
      linarith only [ht,hit]
    obtain ⟨n,h₂,h₃⟩ := a.pay_hits (h.st hi) hg _ (a.third _ hi hc)
    linarith only [h₂,h₃,hit]

end Receipts
end
end R67.Net
