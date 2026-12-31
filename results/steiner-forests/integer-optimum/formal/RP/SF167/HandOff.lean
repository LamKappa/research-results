import RP.SF167.Credited
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Docket
variable (a : Docket g P F h Y T)
open Parcel
variable [DecidableEq D] {c : Finset (Mask D)} {H : Finset E}

theorem whole_pay (I : Finset (Mask D)) (J : Finset V) :
    (∑ i ∈ a.entries J \ I,Net.observed (a.cash J I) (tree g P F J) i)=
      sumOver g T (a.claimCost I J) := by
  unfold Net.observed
  rw [sum_congr (rfl : a.entries J \ I=a.entries J \ I) (g:=a.source I J)
    (fun i hi => a.cash_full (mem_sdiff.mp hi).1 I),a.sources]
  unfold worth
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro U _
  dsimp only
  split
  · rfl
  next hn =>
    rcases a.pertains_or I J r U with he|he
    · exact (hn (mem_sdiff.mpr ⟨he.1,he.2.1⟩)).elim
    rw [he]

theorem dormant (he : e ∉ a.goods J I) : a.receipt I J e=0 := by
  unfold receipt sumOver
  apply sum_eq_zero
  intro r hr
  apply sum_eq_zero
  intro U hu
  dsimp only
  apply mul_eq_zero_of_left
  unfold piece
  split
  next ht =>
    have hf : ¬a.pertains I J r U := fun h => he (a.cash_cross ht h)
    rw [claimCost,ite_eq_right hf,zero_div]
  rfl

theorem issue (J : Finset V) (I : Finset (Mask D)) (H : Finset E) :
    (∑ e ∈ tree g P F J \ H,a.receipt I J e) ≤ p*g.bill (a.goods J I \ H) := by
  have hs : a.goods J I \ H ⊆ tree g P F J \ H := sdiff_subset_sdiff (fun _ he => a.includes he)
    (Subset.refl _)
  have he : (∑ e ∈ a.goods J I \ H,a.receipt I J e)=∑ e ∈ tree g P F J \ H,a.receipt I J e :=
    sum_subset hs fun e he hn => a.dormant fun h => hn (mem_sdiff.mpr ⟨h,(mem_sdiff.mp he).2⟩)
  rw [←he,Net.bill,mul_sum]
  exact sum_le_sum fun _ _ => (a.affordable ..).2

theorem settlement (J : Finset V) (I : Finset (Mask D)) (H : Finset E) :
    sumOver g T (a.claimCost I J) ≤
    (∑ i ∈ a.entries J \ I,Net.observed (a.cash J I) H i)+
     p*g.bill (a.goods J I \ H) + ε*g.bill (tree g P F J) := by
  let X := tree g P F J
  let B := a.entries J \ I
  have he : (∑ i ∈ B,Net.observed (a.cash J I) (X \ H) i) ≤
      p*g.bill (a.goods J I \ H) + ε*g.bill X := by
    unfold Net.observed
    rw [sum_comm]
    have hh : ∀ e ∈ X \ H,(∑ i ∈ B,a.cash J I i e) ≤ a.receipt I J e+ε*g.cost e :=
      fun e he => (sum_le_sum (fun i _ => a.cash_le J I i e)).trans
        (a.bounded_all (a.posts J I) sdiff_subset (mem_sdiff.mp he).1)
    apply (sum_le_sum hh).trans
    rw [sum_add_distrib,←mul_sum]
    exact add_le_add (a.issue J I H) (mul_le_mul_of_nonneg_left (g.bill_mono sdiff_subset) eps_pos.le)
  rw [← a.whole_pay I J,add_assoc]
  apply le_trans _ (add_le_add le_rfl he)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hu : X ⊆ H ∪ (X \ H) := by
    intro e he
    rcases em (e ∈ H) with h|h
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
  exact (sum_le_sum_of_subset_of_nonneg hu (fun j _ _ => a.cash_nn J I i j)).trans_eq
    (sum_union disjoint_sdiff_self_right)

theorem funded_inter (J : Finset V) (I : Finset (Mask D)) (H : Finset E) :
    (prepaid g P).bill (a.used J I ∩ H) = g.bill (a.goods J I ∩ H) := by
  rw [after_price]
  have hd : Disjoint P (a.goods J I) :=
    (g.disjoint_minimal a.minimal).mono_right (support_sub ..)
  congr 1
  ext e
  simp only [used,mem_sdiff,mem_inter,mem_union]
  have : e ∈ P → e ∉ a.goods J I := fun h => disjoint_left.mp hd h
  tauto

theorem funds_cost [Fintype E] (J : Finset V) (I : Finset (Mask D)) :
    (prepaid g P).bill (a.used J I) ≤ g.bill (tree g P F J) := by
  have h := a.funded_inter J I univ
  rw [inter_univ,inter_univ] at h
  exact h.trans_le (g.bill_mono fun _ he => a.includes he)
end Docket
end Era
end
end R67
