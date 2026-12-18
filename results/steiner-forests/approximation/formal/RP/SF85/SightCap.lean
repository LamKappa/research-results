import RP.SF85.Carrier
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

variable [DecidableEq ι] {y b₀ : ι → ℚ} {levels seen : Finset ℚ} {γ δ₀ κ ρ : ℚ}
  {root : Finset E} {X₀ : Finset V} {ℓ : ι → ℚ}

variable {q : Rack V E} {z₀ : Patch V E} {L₁ L₂ : Finset ℚ}
   {rise : ℚ → ℚ} {r₀ : ℕ}

variable {ids : Finset ι} {J₁ J₂ : Finset ι} {f : ι → Pouch D}
    {bands black : Finset ℚ} {C₀ T₀ : ℚ} {A₁ : Finset D} {ν : ι → E → ℚ}


variable {g}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq ι] in
theorem entered.mono (h : g.entered f i₀ U c) (h₀ : c ≤ d) :
    g.entered f i₀ U d := by
  obtain ⟨z,h⟩ := h
  exact ⟨z,nearby_in h (Subset.refl _) h₀⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem visibleSide.mono (h : g.visibleSide U c e) (h₀ : c ≤ d) : g.visibleSide U d e := by
  obtain ⟨x,hx,h⟩ := h
  exact ⟨_,hx,nearby_in h (Subset.refl _) h₀⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem sight_mono (hs : F ⊆ G) (h₀ : c ≤ d) (h₁ : 0 ≤ t) :
    g.sightBill F U c t ≤ g.sightBill G U d t := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    exact mem_filter.mpr ⟨hs (mem_filter.mp he).1,(mem_filter.mp he).2.mono h₀⟩
  exact fun _ _ _ => le_min (g.nn _) h₁

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem sight_split (hs : F ⊆ G ∪ H) (h₁ : 0 ≤ t) :
    g.sightBill F U c t ≤ g.sightBill G U c t + g.bill (H.filter (g.visibleSide U c)) := by
  let W := H.filter (g.visibleSide U c)
  let L := G.filter (g.visibleSide U c)
  let v (e : E) := min (g.cost e) t
  have hv (e) : 0 ≤ v e := le_min (g.nn _) h₁
  apply (sight_mono hs le_rfl h₁).trans
  unfold sightBill
  rw [filter_union]
  have h0 : (∑ e ∈ L ∪ W,v e) + (∑ e ∈ L ∩ W,v e) =
      (∑ e ∈ L,v e)+(∑ e ∈ W,v e) := sum_union_inter
  have hx : 0 ≤ ∑ e ∈ L ∩ W,v e := sum_nonneg fun _ _ => hv _
  exact (le_add_of_nonneg_right hx).trans (h0.trans_le
    (add_le_add le_rfl (sum_le_sum fun _ _ => min_le_left ..)))

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem nearby.reverse (h : g.nearby U x c) (hw : g.within x v t) : g.nearby U v (c+t) := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,(hw.symm.trans h).mono (add_comm ..).le⟩

omit [DecidableEq ι] in
omit [Fintype V] in
theorem Fits.local_cost {q : Patch V E} (h : g.Fits q (tips Z) (g.endsAt f) (twice y) κ)
    (hb : ∀ i ∈ Z,b₀ i ≤ t)
    (hp : ∀ i ∈ Z,y i ≤ b₀ i) (h₁ : 0 ≤ κ) :
    g.bill (q.body.filter (g.visibleSide U c)) ≤
      2*packSize*κ*g.labelsHere f Z y b₀ t U (c+κ*t) := by
  obtain ⟨W,h₀,hs⟩ := h.charged
  let I := g.here f Z b₀ t U (c+κ*t)
  have hsub : q.body.filter (g.visibleSide U c) ⊆ (tips I).biUnion W := by
    intro e he
    obtain ⟨he,x,hx,hv⟩ := mem_filter.mp he
    obtain ⟨⟨i,j⟩,hij,h'⟩ := mem_biUnion.mp (hs he)
    have hi := tip_iff.mp hij
    have h₁' : y i ≤ t := (hp _ hi).trans (hb _ hi)
    have hw := (h₀ _ hij).2 _ h' _ hx
    have hf := hv.reverse (hw.mono (mul_le_mul_of_nonneg_left h₁' h₁))
    exact mem_biUnion.mpr ⟨(i,j),tip_iff.mpr (mem_filter.mpr ⟨hi,hb _ hi,j,hf⟩),h'⟩
  have h' : tips I ⊆ tips Z := tips_sub (filter_subset _ _)
  refine (g.bill_mono hsub).trans ((g.bill_family _ _).trans
    ((sum_le_sum (s:=tips I) fun i hi => (h₀ _ (h' hi)).1).trans_eq ?_))
  rw [←mul_sum,tips_total]
  change κ*(2*packSize*g.labelsHere f Z y b₀ t U (c+κ*t)) = _
  ring

end
end R85.Net

