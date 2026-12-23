module

public import OFT.Dyadic

/-! Two cuts pay for a whole group with a single volume charge.
The missed jobs at the cuts need not be the same. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
variable {ι : Type}

/-- The offline labels at or to the left of g. -/
def volumeTo (O : Finset ι) (l : ι → ℤ) (Λ : ℝ) (g : ℤ) :=
  2*Λ * ∑ i ∈ O with l i ≤ g, dy (l i)

theorem volume_nn (O : Finset ι) (l : ι → ℤ) {Λ : ℝ} (hn : 0 ≤ Λ) (g : ℤ) :
    0 ≤ volumeTo O l Λ g :=
  mul_nonneg (mul_nonneg (by norm_num) hn) (sum_nonneg fun _ _ => (dy_pos _).le)

theorem volume_le {O : Finset ι} {l : ι → ℤ} {g k : ℤ} {Λ : ℝ} (hn : 0 ≤ Λ)
    (h : ∀ i ∈ O, l i ≤ k → l i ≤ g) :
    volumeTo O l Λ k ≤ volumeTo O l Λ g := by
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hn)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (dy_pos _).le)
  intro i hi
  obtain ⟨hi,hk⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,h _ hi hk⟩

def Cut (U : Finset ι) (h : ι → ℤ) (k : ℤ) (v : ℝ) (b : ℕ) : Prop :=
  ∃ E : Finset ι, E.card ≤ b ∧ ∀ R : Finset ι, R ⊆ U →
    (∀ j ∈ R, h j < k) → Disjoint R E → ∑ j ∈ R, dy (h j) ≤ v

def Cuts (U O : Finset ι) (h l : ι → ℤ) (Λ : ℝ) : Prop :=
  ∀ i ∈ U, Cut U h (h i) (volumeTo O l Λ (h i - 1)) 1 ∧
    Cut U h (h i + 1) (volumeTo O l Λ (h i) + Λ * dy (h i + 1)) 2

theorem group_algebra {D Z L n V Λ : ℝ} (hd : 0 < D) (hz : D ≤ Z)
    (hl : D*L ≤ V+D) (hh : Z*n - (Z-D)*L ≤ V+(2+2*Λ)*Z) :
    n ≤ 3+2*Λ - D/Z + V/D := by
  have hz' := hd.trans_le hz
  have h := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hz)
  have h' := mul_le_mul_of_nonneg_left hh hd.le
  field_simp
  linarith only [h,h']

variable {U G O : Finset ι} {h l : ι → ℤ} {Λ : ℝ} {g k : ℤ}

theorem low_group {v : ℝ} (hc : Cut U h k v 1) (hs : G ⊆ U)
    (hl : ∀ i ∈ G, g ≤ h i) (hh : ∀ i ∈ G, h i < k) :
    dy g * G.card ≤ v + dy g := by
  classical
  obtain ⟨E,he,hw⟩ := hc
  have hf : G \ E ⊆ G := sdiff_subset
  have h' := hw _ (hf.trans hs) (fun i hi => hh i (hf hi)) sdiff_disjoint
  have h'' : dy g * (G \ E).card ≤ v := by
    refine le_trans ?_ h'
    simpa [mul_comm] using sum_le_sum (s:=G \ E) fun i hi => dy_mono (hl i (hf hi))
  have hcard : (G.card:ℝ) ≤ ((G \ E).card:ℝ)+1 := by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=G) (t:=E)).trans (Nat.add_le_add_left he _)
  linarith [mul_le_mul_of_nonneg_left hcard (dy_pos g).le]

theorem high_group {v : ℝ} (hc : Cut U h (k+1) v 2) (hs : G ⊆ U)
    (hh : ∀ i ∈ G, h i ≤ k) :
    ∑ i ∈ G, dy (h i) ≤ v + 2*dy k := by
  classical
  obtain ⟨E,he,hw⟩ := hc
  have hf : G \ E ⊆ G := sdiff_subset
  have h' := hw _ (hf.trans hs) (fun i hi => Int.lt_add_one_of_le (hh i (hf hi))) sdiff_disjoint
  rw [←sum_sdiff hf,add_comm]
  apply add_le_add h'
  have hsmall : G \ (G \ E) ⊆ E := by
    intro i hi
    obtain ⟨hi,hne⟩ := mem_sdiff.mp hi
    exact by_contra fun h => hne (mem_sdiff.mpr ⟨hi,h⟩)
  have hcard : ((G \ (G \ E)).card : ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card hsmall).trans he
  exact le_trans (sum_le_sum fun i hi => dy_mono (hh i (mem_sdiff.mp hi).1))
    (by simpa using mul_le_mul_of_nonneg_right hcard (dy_pos k).le)

theorem group_volume (hl : ∀ i ∈ G, g ≤ h i) :
    dy k*G.card - (dy k-dy g)*(G.filter fun i => h i < k).card ≤
    ∑ i ∈ G, dy (h i) := by
  have h' (i : ι) (hi : i ∈ G) :
      dy k - (if h i < k then dy k - dy g else 0) ≤ dy (h i) := by
    split
    · rw [sub_sub_cancel]; exact dy_mono (hl i hi)
    · rename_i e;rw [sub_zero];exact dy_mono (le_of_not_gt e)
  have e := sum_le_sum h'
  rw [sum_sub_distrib,←sum_filter] at e
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using e

theorem group_bound (hc : Cuts U O h l Λ) (hn : 0 ≤ Λ)
    (hs : G ⊆ U) (hl : ∀ i ∈ G, g ≤ h i)
    (hgap : ∀ j ∈ G, ∀ i ∈ O, l i ≤ h j → l i ≤ g) :
    (G.card:ℝ) ≤ 3 + 2*Λ + volumeTo O l Λ g / dy g := by
  rcases G.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero]
    exact add_nonneg (by linarith) (div_nonneg (volume_nn O l hn g) (dy_pos _).le)
  obtain ⟨j,hj,hmax⟩ := G.exists_max_image h he
  obtain ⟨h1,h2⟩ := hc j (hs hj)
  have h3 := low_group h1 ((filter_subset (fun i => h i < h j) G).trans hs)
    (fun i hi => hl i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
  have h4 := (group_volume (k:=h j) hl).trans (high_group h2 hs hmax)
  have h5 := volume_le hn (hgap j hj)
  have h6 := volume_le (k:=h j-1) (O:=O) (l:=l) (g:=g) hn (fun i hi h' => hgap j hj i hi (by omega))
  rw [dy_succ] at h4
  have ht := group_algebra (Λ:=Λ) (V:=volumeTo O l Λ g) (n:=G.card)
    (dy_pos g) (dy_mono (hl j hj)) (h3.trans (add_le_add h6 le_rfl)) (by linarith only [h4,h5])
  linarith [div_nonneg (dy_pos g).le (dy_pos (h j)).le]

end OFT
