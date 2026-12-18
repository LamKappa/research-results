import RP.SF85.StrandPosts
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}
variable {W W' : Finset (V × V)}

variable {z c : ℚ}

omit [Fintype V] [DecidableEq V] in
theorem erase_estimate {i : E} (hw : ∀ i ∈ T, w i ≤ c) (hc : 0 ≤ c) :
    (∑ i ∈ T, w i) ≤ (∑ i ∈ T.erase i, w i)+c := by
  by_cases hi : i ∈ T
  · rw [← add_sum_erase _ _ hi,add_comm]
    exact add_le_add le_rfl (hw i hi)
  rw [erase_eq_of_notMem hi]
  exact le_add_of_nonneg_right hc

theorem edge_diameter (hf : g.forest Q) (hw : g.walk Q a v)
    (ht : T = g.path Q a v) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (h1 : ∀ e ∈ T, 0 ≤ w e ∧ w e ≤ c ∧ w e ≤ g.cost e)
    (h2 : ∀ i ∈ T, 0 < w i → ∀ j ∈ T, 0 < w j →
      ∃ x y, g.edgeEnd i x ∧ g.edgeEnd j y ∧ g.bill (g.path Q x y) ≤ z) :
    ∑ e ∈ T, w e ≤ z+2*c := by
  let S := T.filter fun e => 0 < w e
  have hs : S ⊆ T := filter_subset _ _
  have he : (∑ e ∈ S, w e) = ∑ e ∈ T, w e :=
    sum_subset hs fun e hi hn => le_antisymm
      (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi,h⟩)) (h1 e hi).1
  rw [← he]
  rcases S.eq_empty_or_nonempty with h0|hn
  · rw [h0,sum_empty];linarith only [hc,hz]
  obtain ⟨i,hi,hmax⟩ := exists_max_image S (fun e => (g.face Q a e).card) hn
  obtain ⟨j,hj,hmin⟩ := exists_min_image S (fun e => (g.face Q a e).card) hn
  obtain ⟨x,y,hx,hy,hxy⟩ := h2 i (hs hi) (mem_filter.mp hi).2 j (hs hj) (mem_filter.mp hj).2
  have he₁ := erase_estimate (i:=i) (w:=w) (T:=S) (fun e he => (h1 _ (hs he)).2.1) hc
  have he₂ := erase_estimate (i:=j) (w:=w) (T:=S.erase i)
    (fun e he => (h1 _ (hs (mem_erase.mp he).2)).2.1) hc
  have h3 (e) (he : e ∈ (S.erase i).erase j) : e ∈ S := (mem_erase.mp (mem_erase.mp he).2).2
  have h4 : (S.erase i).erase j ⊆ g.path Q x y := by
    intro e hem
    have he := h3 _ hem
    exact g.extreme_spans hf hw (ht.subset (hs hi)) (ht.subset (hs hj)) (ht.subset (hs he))
      (hmax e he) (hmin e he) hx hy (mem_erase.mp (mem_erase.mp hem).2).1 (mem_erase.mp hem).1
  have h5 : (∑ e ∈ (S.erase i).erase j, w e) ≤ g.bill (g.path Q x y) :=
    le_trans (sum_le_sum (fun e he => (h1 _ (hs (h3 e he))).2.2)) (g.bill_mono h4)
  linarith only [h5,hxy,he₁,he₂]

theorem marked_diameter (hf : g.forest Q) (he : g.coversEdges Q B)
    (hz : 0 ≤ z) (hc : 0 ≤ c)
    (h1 : ∀ e ∈ Q, 0 ≤ w e ∧ w e ≤ c ∧ w e ≤ g.cost e)
    (h2 : ∀ i ∈ Q, 0 < w i → ∀ j ∈ Q, 0 < w j → g.usersOf Q B i=g.usersOf Q B j →
      ∃ x y, g.edgeEnd i x ∧ g.edgeEnd j y ∧ g.bill (g.path Q x y) ≤ z) :
    (∑ e ∈ Q, w e) ≤ 2*(B.card:ℚ)*(z+2*c) := by
  rw [← g.strand_sum Q B w]
  have hn : (g.labelsOf Q B).card ≤ 2*B.card := g.strand_count hf he
  have hn' : ((g.labelsOf Q B).card:ℚ) ≤ 2*(B.card:ℚ) := by exact_mod_cast hn
  have h (W) (hu : W ∈ g.labelsOf Q B) : ∑ e ∈ g.strand Q B W, w e ≤ z+2*c := by
    obtain ⟨_,⟨a,v,hw,hv⟩,_⟩ := g.strand_line hf he hu
    exact g.edge_diameter hf hw hv hz hc (fun _ h => h1 _ (mem_filter.mp h).1)
      (fun _ hi hp _ hj hq => h2 _ (mem_filter.mp hi).1 hp _ (mem_filter.mp hj).1 hq
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn' (by linarith only [hz,hc])


end
end R85.Net

