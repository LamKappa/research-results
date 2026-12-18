import RP.SF85.Deployment
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable [Fintype E] {ι : Type} {Z Z₁ Z₂ : Finset ι}
   {r s vₜ : ι → V} {y₀ m : ι → ℚ} {D₀ D₁ R δ α β : ℚ} {i₀ j₀ : ι}


theorem prune_route [Nonempty V] (hg : g.Guard F X D₀ R)
    (hr : g.Faces F X U D₀) (hi : g.independent F U)
    (hcard : X.card ≤ 2*Z.card) (hstart : Z.image r ⊆ X)
    (hx : ∀ i ∈ Z,s i ∈ U)
    (h₀ : ∀ i ∈ Z,g.traced F W₁ (r i) (vₜ i) (s i) (m i)) :
    ∃ p₀ : Deployment g Z r U m D₀ R,p₀.frame ⊆ F ∧ p₀.hooks ⊆ W₁ := by
  let A := X ∪ Z.image vₜ
  have hs : X ⊆ A := subset_union_left
  let L (i : ι) := g.path F (r i) (vₜ i)
  let H := Z.biUnion L
  have hF : H ⊆ F := biUnion_subset.mpr fun _ _ => g.path_sub ..
  have main (i) (hi' : i ∈ Z) :
      g.walk H (r i) (vₜ i) ∧ g.path H (r i) (vₜ i)=L i ∧
      g.shortIn H (r i) (vₜ i) (m i-g.metric (vₜ i) (s i)) := by
    have hL : L i ⊆ H := subset_biUnion_of_mem _ hi'
    obtain ⟨C,hc,hw,hb⟩ := (h₀ _ hi').1
    have hq := g.path_walk hg.forest (g.lift_walk hw hc)
    exact ⟨g.lift_walk hq hL,g.sub_path_eq hg.forest (g.lift_walk hq hL) hF,
      L i,hL,hq,(g.bill_mono (g.path_min hw hc)).trans hb⟩
  have hc' : g.coversEdges H A := by
    intro e he
    obtain ⟨i,hi',hL⟩ := mem_biUnion.mp he
    obtain ⟨hw,he,_⟩ := main i hi'
    exact ⟨(r i,vₜ i),(g.users_mem (hs (hstart (mem_image_of_mem _ hi')))
      (mem_union_right _ (mem_image_of_mem _ hi')) hw).mpr (he.symm.subset hL)⟩
  obtain ⟨B,hB,hc,hg',hr'⟩ := (hg.more hs).trim (hr.more hs) hF hc'
  have hbc : B.card ≤ 20*Z.card := by
    have hh : A.card ≤ 3*Z.card := (card_union_le _ _).trans
      ((Nat.add_le_add hcard card_image_le).trans (by omega))
    exact hc.trans (by omega)
  refine ⟨⟨H,B,vₜ,s,hg',hbc,
    fun _ h => hB (hs (hstart (mem_image_of_mem _ h))),
    fun _ h => hB (mem_union_right _ (mem_image_of_mem _ h)),hx,
    fun _ h => (h₀ _ h).2.2,fun _ h => (main _ h).2.2,?_,
    fun _ hx' _ hy hw => hi _ hx' _ hy (g.lift_walk hw hF),hr'⟩,hF,?_⟩
  · intro e he
    obtain ⟨i,hi',ht⟩ := mem_biUnion.mp he
    exact ⟨_,hi',(main _ hi').2.1.symm.subset ht⟩
  intro z hz
  obtain ⟨i,h,rfl⟩ := mem_image.mp hz
  exact (h₀ _ h).2.1

theorem place [Nonempty V] (R : ℚ) (hD : 1 ≤ D₀) (hH : g.routesTo F (Z.image r) U)
    (hc : ∀ i ∈ Z,g.nearby U (r i) (m i)) (S : Finset E) :
    ∃ p₀ : Deployment g Z r U (fun i => factor D₀*m i) D₀ R,
      D₀*(g.bill (p₀.frame \ S)+g.fare p₀.hooks) ≤ 2*(g.boosted S D₀ hD).bill F := by
  obtain ⟨Q,hq⟩ := (g.boosted S D₀ hD).grove (H:=F) (X:=Z.image r) (U:=U) hH
  obtain ⟨A,hA,hsmall,ha,hc'⟩ := hq.mark
  obtain ⟨W,hW⟩ := g.hang hD (H:=Q) (r:=r) (U:=U)
    (fun _ h => hq.reach _ (mem_image_of_mem _ h)) hc
  choose! s hs v hv using hW.traces
  obtain ⟨p₀,hp,hw⟩ := g.prune_route (hq.guard hA ha hc' R) (hq.faces hA ha hc')
    hq.independent (show (Z.image r ∪ A).card ≤ 2*Z.card from
      (card_union_le _ _).trans ((Nat.add_le_add card_image_le (hsmall.trans card_image_le)).trans_eq
        (two_mul _).symm)) subset_union_left hs hv
  have h1 := (mul_le_mul_of_nonneg_left (g.bill_mono (sdiff_subset_sdiff hp (Subset.refl S)))
    (zero_le_one.trans hD)).trans (g.raised_bound Q S hD).2.2
  have h2 := (mul_le_mul_of_nonneg_left (g.fare_mono hw) (zero_le_one.trans hD)).trans
    (hW.cost.trans (g.raised_bound Q S hD).1)
  exact ⟨p₀,by linarith only [h1,h2,hq.best F hH]⟩

end
end R85.Net

