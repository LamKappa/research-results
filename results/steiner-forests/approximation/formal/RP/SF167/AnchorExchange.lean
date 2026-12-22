import RP.SF167.AnchorRent
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

open ForestDP
namespace Anchored
variable {z : V → V} {c : ℚ}


theorem contact_cap (hd : ∀ v, d v ≤ p v)
    (hs : H ⊆ F) (hx : g.connectedTo H S x) :
    p x ≤ peak d S + ∑ U ∈ g.parts F, reserve p d S U := by
  let U := g.block F x
  obtain ⟨y,hy,h1⟩ := hx
  have ht : (S ∩ U).Nonempty :=
    ⟨_,mem_inter.mpr ⟨hy,g.in_block.mpr (g.walk_symm (g.lift_walk h1 hs))⟩⟩
  have h2 : reserve p d S U ≤ ∑ T ∈ g.parts F, reserve p d S T :=
    single_le_sum (f:=reserve p d S) (fun _ _ => reserve_nonneg hd) (g.mem_parts F x)
  have h3 : peak d (S ∩ U) ≤ peak d S :=
    peak_le (peak_nn _ _) (fun _ h => le_peak _ (mem_inter.mp h).1)
  have h4 : p x ≤ peak p U := le_peak _ (g.block_self _ _)
  rw [reserve,ite_eq_left ht] at h2
  linarith only [h2,h3,h4]

theorem reattach (hp : ∀ x, 0 ≤ p x) (hd : ∀ v, d v ≤ p v)
    (hs : H ⊆ F) (hc : g.joins C S) :
    g.rent (H ∪ C) p ≤ g.rent H (outsideValue g H S p) +
      peak d S + ∑ U ∈ g.parts F, reserve p d S U := by
  obtain ⟨B,hb,he⟩ := g.rent_selected (H ∪ C) hp
  have hh : g.independent H B :=
    fun _ hv _ hu hw => hb _ hv _ hu (g.lift_walk hw subset_union_left)
  let K := g.visited H S B
  let r := peak d S + ∑ U ∈ g.parts F, reserve p d S U
  have hn : 0 ≤ r := add_nonneg (peak_nn _ _) (sum_nonneg fun _ _ => reserve_nonneg hd)
  have hsK : K ⊆ g.visited (H ∪ C) S B := by
    intro x hx
    obtain ⟨h1,y,hy,h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h1,_,hy,g.lift_walk h2 subset_union_left⟩
  have h1 : K.card ≤ 1 := (card_le_card hsK).trans (g.touched_once hc hb)
  have h2 : ∑ v ∈ K, p v ≤ r := by
    have hu : ∑ v ∈ K, p v ≤ ∑ _v ∈ K, r :=
      sum_le_sum (fun _ h => contact_cap g hd hs (mem_filter.mp h).2)
    rw [sum_const,nsmul_eq_mul] at hu
    exact hu.trans (mul_le_of_le_one_left hn (by exact_mod_cast h1))
  have h3 := g.rent_caps (outsideValue g H S p) hh
  have h4 : ∑ v ∈ B, outsideValue g H S p v = ∑ v ∈ B \ K, p v := by
    rw [show B \ K = B.filter (fun v => ¬g.connectedTo H S v) by
      ext x; simp only [K,visited,mem_sdiff,mem_filter]; tauto,sum_filter]
    exact sum_congr rfl fun i _ => by simp [outsideValue]
  rw [he,add_assoc]
  rw [h4] at h3
  exact (sum_sdiff (f:=p) (show K ⊆ B from filter_subset _ _)).symm.trans_le (add_le_add h3 h2)

theorem minimum_exchange (hf : g.Stable F p) (hd : g.Prices F M p d)
    (hopt : Minimum g F S p H) :
    H ⊆ F ∧ ∀ C, g.joins C S →
      g.score (H ∪ C) p + ((∑ v ∈ S, d v)-peak d S) + g.bill (H ∩ C) ≤
        g.score F p + g.bill C := by
  refine ⟨hopt.sub,?_⟩
  intro C hc
  obtain ⟨I,hi,hu⟩ := unhit_rent g hf hd S
  have h1 : value g H S p ≤ value g I S p := hopt.lower _ hi
  have h2 := reattach g hf.nn (fun x => (g.prices_bound hd x).2) hopt.sub hc
  change g.score (H ∪ C) p + _ + g.bill (H ∩ C) ≤ _
  unfold value at h1 hu
  unfold score at hu ⊢
  change g.rent (H ∪ C) p ≤ g.rent H (outsideValue g H S p)+_+_ at h2
  linarith only [h1,hu,h2,g.bill_union H C]

/-- An explicitly priced choice made without knowing any connecting
material. Only a one-label-per-vertex dynamic program is needed. -/
theorem exchange (hf : g.Stable F p) (hd : g.Prices F M p d) (S : Finset V) :
    let H := prune g F S p
    H ⊆ F ∧ ∀ C, g.joins C S →
      g.score (H ∪ C) p + ((∑ v ∈ S, d v)-peak d S) + g.bill (H ∩ C) ≤
        g.score F p + g.bill C := by
  exact minimum_exchange g hf hd (prune_opt g hf.forest hf.nn S)
end Anchored

end
end R67.Net
