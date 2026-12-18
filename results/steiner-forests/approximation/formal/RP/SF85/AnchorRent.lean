import RP.SF85.AnchorProgram
namespace R85.Net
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


def reserve (p d : V → ℚ) (S U : Finset V) :=
  if (S ∩ U).Nonempty then peak p U - peak d (S ∩ U) else 0

omit [Fintype V] in
theorem reserve_nonneg {S U : Finset V} (hd : ∀ v, d v ≤ p v) : 0 ≤ reserve p d S U := by
  unfold reserve
  split
  · exact sub_nonneg.mpr (peak_le (peak_nn _ _)
      fun _ hv => (hd _).trans (le_peak _ (mem_inter.mp hv).2))
  exact le_rfl

theorem one_tree (hf : g.Stable F p) (ht : T ⊆ F) (hu : U ∈ g.parts F)
    (ha : g.Authorized F p d S U (g.partEdges F T U))
    (hb : g.independent (F \ T) B) (ho : ∀ x ∈ B, ¬g.connectedTo (F \ T) S x) :
    (∑ x ∈ B ∩ U, p x) + (∑ x ∈ S ∩ U, d x) + reserve p d S U ≤
      peak p U + g.bill (g.partEdges F T U) := by
  rcases (S ∩ U).eq_empty_or_nonempty with he|hn
  · obtain ⟨a,ha'⟩ := g.nonempty_part hu
    have h1 : (B ∩ U).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      obtain ⟨h3,h4⟩ := mem_inter.mp hy
      apply hb x h1 y h3
      simpa using g.owned_piece (C:=∅) hf.forest ht hu h2 h4 ha'
        (by simp [ha.1 he,Split.Same])
    simp only [reserve,he,Finset.not_nonempty_empty,ite_false,sum_empty,add_zero]
    exact (peak_one p inter_subset_right h1).trans (le_add_of_nonneg_right (g.bill_nn _))
  · obtain ⟨a,ha',hcut⟩ := ha.2 hn
    have hout := g.outside (C:=∅) (B:=B) hf.forest ht hu (by simpa using hb) ha' S
    have h1 : g.visited (F \ T) S B = ∅ :=
      eq_empty_of_forall_notMem fun _ h => ho _ (mem_filter.mp h).1 (mem_filter.mp h).2
    rw [union_empty,h1,empty_inter,sdiff_empty] at hout
    have hle := hcut _ inter_subset_right hout
    rw [reserve,ite_eq_left hn]
    linarith only [hle]

theorem unhit_rent (hf : g.Stable F p) (hd : g.Prices F M p d)
    (S : Finset V) :
    ∃ I ⊆ F, value g I S p + (∑ v ∈ S, d v)+(∑ U ∈ g.parts F, reserve p d S U)
      ≤ g.score F p := by
  obtain ⟨T,ht,ha⟩ := g.authorize hd S
  let I := F \ T
  obtain ⟨U,hu,he⟩ := g.rent_selected I (value_nn g hf.nn I S)
  let B := U.filter fun x => ¬g.connectedTo I S x
  have hb : g.independent I B :=
    fun x hx y hy => hu x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  have ho : ∀ x ∈ B, ¬g.connectedTo I S x := fun _ hx => (mem_filter.mp hx).2
  have h1 := sum_le_sum fun X hx => one_tree g hf ht hx (ha _ hx) hb ho
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,g.sum_parts,g.sum_parts,g.owned_bill] at h1
  have hr : g.rent I (outsideValue g I S p) = ∑ x ∈ B, p x := by
    rw [he]
    unfold B
    rw [sum_filter]
    exact sum_congr rfl fun x _ => by simp [outsideValue]
  refine ⟨I,sdiff_subset,?_⟩
  unfold value score
  unfold rent at hr ⊢
  have hi : g.bill I + g.bill T = g.bill F := g.bill_diff ht
  linarith only [hi,h1,hr]

end Anchored

end
end R85.Net

