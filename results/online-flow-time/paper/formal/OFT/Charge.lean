module

public import OFT.Group

/-! Group by the predecessor offline label, with an extra sentinel
at the least occupied waiting level. The labels need not be consecutive. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
variable {ι : Type} {U O : Finset ι} {h l : ι → ℤ} {Λ : ℝ}

theorem total_volume (O : Finset ι) (l : ι → ℤ) (hn : 0 ≤ Λ) (S : Finset ℤ) :
    ∑ g ∈ S, volumeTo O l Λ g / dy g ≤ 4*Λ*O.card := by
  have he (g : ℤ) : volumeTo O l Λ g / dy g =
      2*Λ * ∑ i ∈ O, if l i ≤ g then dy (l i) / dy g else 0 := by
    rw [volumeTo,mul_div_assoc,←sum_filter,div_eq_mul_inv,sum_mul]
    simp only [div_eq_mul_inv]
  simp only [he]
  rw [←mul_sum,sum_comm]
  have h' (i : ι) : (∑ g ∈ S, if l i ≤ g then dy (l i) / dy g else 0) ≤ 2 := by
    rw [←sum_filter];exact dy_ratio S _
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=O) (fun i _ => h' i))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn)).trans ?_
  simp only [sum_const,nsmul_eq_mul];exact le_of_eq (by ring)

theorem grouping (hne : U.Nonempty) (h l : ι → ℤ) (O : Finset ι) :
    ∃ S : Finset ℤ, S.card ≤ O.card+1 ∧ ∃ id : ι → ℤ, (∀ i ∈ U, id i ∈ S) ∧
      (∀ i ∈ U, id i ≤ h i) ∧ ∀ i ∈ U, ∀ j ∈ O, l j ≤ h i → l j ≤ id i := by
  classical
  obtain ⟨j,_,hj⟩ := U.exists_min_image h hne
  let S := insert (h j) (O.image l)
  let G (i : ι) := S.filter (· ≤ h i)
  have hn (i : ι) (hi : i ∈ U) : (G i).Nonempty :=
    ⟨h j,mem_filter.mpr ⟨mem_insert_self ..,hj i hi⟩⟩
  let id (i : ι) := if hi : i ∈ U then (G i).max' (hn i hi) else 0
  have hx (i : ι) (hi : i ∈ U) : id i ∈ G i := by
    simp only [id,dite_eq_left hi]
    exact max'_mem _ _
  refine ⟨S,(card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1),id,
    fun i hi => (mem_filter.mp (hx i hi)).1,fun i hi => (mem_filter.mp (hx i hi)).2,?_⟩
  intro i hi x hx' hle
  simp only [id,dite_eq_left hi]
  exact le_max' _ _ (mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ hx'),hle⟩)

theorem charge (hc : Cuts U O h l Λ) (hn : 0 ≤ Λ) :
    (U.card:ℝ) ≤ (3+2*Λ)*(O.card+1:ℝ)+4*Λ*O.card := by
  rcases U.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨S,hs,f,hf,hl,hg⟩ := grouping he h l O
  have hh (g : ℤ) : (∑ i ∈ U with f i = g, (1:ℝ)) ≤ 3+2*Λ + volumeTo O l Λ g / dy g := by
    simp only [sum_const,nsmul_eq_mul,mul_one]
    apply group_bound hc hn (filter_subset ..)
    · intro i hi
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      rw [←e];exact hl i hi
    · intro j hj i hi hle
      obtain ⟨hj,e⟩ := mem_filter.mp hj
      rw [←e];exact hg j hj i hi hle
  have hsum := sum_le_sum (s:=S) (fun i _ => hh i)
  rw [sum_fiberwise_of_maps_to hf,sum_add_distrib] at hsum
  simp only [sum_const,nsmul_eq_mul,mul_one] at hsum
  have hd : (S.card:ℝ) ≤ (O.card:ℝ)+1 := by exact_mod_cast hs
  rw [mul_comm (3+2*Λ)]
  exact hsum.trans (add_le_add (mul_le_mul_of_nonneg_right hd (by linarith)) (total_volume O l hn S))

theorem charge_jobs [DecidableEq ι] {Q : Finset ι} {β n : ℝ}
    (hc : Cuts (Q \ O) O h l Λ) (hn : 0 ≤ Λ) (hb : 0 ≤ β)
    (ho : O.Nonempty) (bal : n ≤ (β+1)*(Q.card+1:ℝ)) :
    n ≤ 8*(β+1)*(1+Λ)*O.card := by
  have hU := charge hc hn
  have hq : (Q.card:ℝ) ≤ ((Q \ O).card:ℝ)+O.card := by exact_mod_cast card_le_card_sdiff_add_card
  have hone : 1 ≤ (O.card:ℝ) := by exact_mod_cast (show 1 ≤ O.card from card_pos.mpr ho)
  have he : (Q.card:ℝ)+1 ≤ (8*(1+Λ))*O.card := by
    linarith [mul_le_mul_of_nonneg_left hone hn]
  refine bal.trans ((mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ β+1)).trans_eq ?_)
  ring

end OFT
