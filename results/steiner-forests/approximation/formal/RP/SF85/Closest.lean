import RP.SF85.PairJump
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}


theorem last_tip (hf : g.forest F) (hw : g.walk F a x) (hn : a ≠ x) :
    ∃ i ∈ g.path F a x, g.tip F a i = x := by
  have hp : (g.path F a x).Nonempty := by
    by_contra hh
    have he := g.path_walk hf hw
    rw [not_nonempty_iff_eq_empty.mp hh] at he
    exact hn (g.empty_eq he)
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ (fun i => (g.face F a i).card) hp
  have hb := g.path_origin hw hi
  refine ⟨_,hi,g.path_inj hf (g.walk_symm (g.heel_connected hb).2) hw
    (Subset.antisymm (g.path_tip_sub hf hw hi) ?_)⟩
  intro j hj
  apply (g.in_tip hf hb (g.path_sub _ _ _ hj)).mpr
  rcases g.face_chain F a x i j hi hj hw with h|h
  · exact h
  exact (eq_of_subset_of_card_le h (hmin _ hj)).symm.subset

theorem trace_match (hf : g.forest F) (hm : g.marks F a B)
    (hh : g.PairJump F l i j) (ha : a ∈ B) (hz : ∀ x ∈ B, l x=0) :
    g.imprint F a B i = g.imprint F a B j := by
  ext x
  simp only [imprint,Split.side,mem_inter]
  apply and_congr_right
  intro hx
  have hw := hm _ hx
  rw [g.face_path (g.walk_symm hw),g.face_path (g.walk_symm hw)]
  exact (PairJump.path g hf hh hw).mp ((hz a ha).trans (hz x hx).symm)

theorem relation_after (hf : g.forest F) (hm : g.marks F a B)
    (hj : g.PairJump F l i j) (ha : a ∈ B) (hz : ∀ x ∈ B, l x=0)
    (hu : g.Foot F a B x u) (hi : i ∈ g.path F a u) (hn : j ∉ g.path F a u)
    (he : e ∈ g.path F a u) (ht : g.tip F a e=u) :
    e ∈ g.segment F a B (g.imprint F a B i) := by
  have hb := g.path_origin hu.1 he
  have ho : e ∈ g.hull F a B := (mem_inter.mp (hu.2.subset he)).2
  have hie := (g.in_tip hf hb hj.first).mp (ht.symm ▸ hi : i ∈ g.path F a (g.tip F a e))
  have hs : g.imprint F a B e ⊆ g.imprint F a B i := inter_subset_inter (Subset.refl _) hie
  have ht' := g.trace_match hf hm hj ha hz
  obtain ⟨b,hb'⟩ := g.touched_hull hm ho
  have hm' := hs hb'
  rw [ht'] at hm'
  have hx : g.face F a j ⊆ g.face F a e := by
    rcases g.face_nested F a j hj.second e hb.1 with h|h|h
    · exact h
    · exact False.elim (hn (by rw [← ht]; exact (g.in_tip hf hb hj.second).mpr h))
    · exact False.elim (disjoint_left.mp h (mem_inter.mp hm').2 (mem_inter.mp hb').2)
  exact mem_filter.mpr ⟨ho,Subset.antisymm hs (ht'.subset.trans
    (inter_subset_inter (Subset.refl _) hx))⟩

theorem station_tip (hf : g.forest F) (hm : g.marks F a B)
    (hj : g.PairJump F l i j) (ha : a ∈ B) (hz : ∀ x ∈ B, l x=0)
    (hu : g.Foot F a B x u) (h1 : l u ≠ 0) :
    ∃ e ∈ g.segment F a B (g.imprint F a B i), g.tip F a e = u := by
  obtain ⟨e,he,ht⟩ := g.last_tip hf hu.1 (fun h => h1 (h ▸ hz a ha))
  have hn : ¬ (i ∈ g.path F a u ↔ j ∈ g.path F a u) :=
    fun h => h1 (((PairJump.path g hf hj hu.1).mpr h).symm.trans (hz a ha))
  refine ⟨e,?_,ht⟩
  by_cases hi : i ∈ g.path F a u
  · exact g.relation_after hf hm hj ha hz hu hi (fun h => hn (iff_of_true hi h)) he ht
  rw [g.trace_match hf hm hj ha hz]
  exact g.relation_after hf hm (PairJump.flip g hj) ha hz hu
    (by by_contra hj; exact hn (iff_of_false hi hj)) hi he ht


end
end R85.Net

