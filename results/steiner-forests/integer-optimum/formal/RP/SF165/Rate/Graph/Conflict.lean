import RP.SF165.Rate.Graph.CutCount
import RP.SF165.Rate.Graph.Bridge

/-! Two conflicting usable ports. The symmetric difference of their two
isolating cuts separates the sides, and contains all four special edges
in its edge boundary. Uncrossing it with a putative three-cut would have
to pay for four isolated ports using at most seven edges. -/
namespace R65.Rate.Graph.Zone
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h a b i j k : E}
  {Z : Zone G h} {r : Bool} {S T X Y : Finset V}

theorem Isolated.partner (hs : Z.Isolated r i X) (c : Code G v)
    (hw : (Z.along X).card=2) (ha : a ∈ Z.along X) :
    ∃ p,a ≠ p ∧ Z.along X={a,p} ∧ v a+v p=v i := by
  obtain ⟨u,p,hn,he⟩ := card_eq_two.mp hw
  have h := hs.label c
  rw [he,sum_pair hn] at h
  rw [he,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨p,hn,he,h⟩
  exact ⟨u,Ne.symm hn,he.trans (pair_comm ..),(add_comm ..).trans h⟩

theorem separate_contacts (c : Code G v)
    (hv : Z.Isolated r i S) (hs : Z.along S = {a,b}) (hn : a ≠ b)
    (hx : Z.Isolated (!r) j X) (hy : Z.Isolated (!r) k Y) (hj : j ≠ k)
    (dx : (Z.along X).card = 2) (dy : (Z.along Y).card = 2)
    (ha : a ∈ Z.along X) (hb : b ∈ Z.along Y) :
    Disjoint (Z.along X) (Z.along Y) := by
  obtain ⟨p,_,hp,hu⟩ := hx.partner c dx ha
  obtain ⟨q,_,hq,hw⟩ := hy.partner c dy hb
  have hh := hv.label c
  rw [hs,sum_pair hn] at hh
  have hpb : p ≠ b := by
    intro e;subst p
    have eq := c.unique (hh.symm.trans hu)
    subst j
    exact opp_distinct c hv.one.1 hv.one.2.1 hx.one.1
  have haq : a ≠ q := by
    intro e;subst q
    have eq := c.unique (hh.symm.trans ((add_comm ..).trans hw))
    subst k
    exact opp_distinct c hv.one.1 hv.one.2.1 hy.one.1
  have hpq : p ≠ q := by
    intro e;subst q
    have ht := port_diff c hx.one.1 hy.one.1 hj
    rw [← hu,← hw,add_add_add_comm,bits_add,add_zero,hh] at ht
    exact hv.one.2.1 (c.unique ht)
  rw [hp,hq]
  exact disjoint_left.mpr fun u h₁ h₂ => by
    simp only [mem_insert,mem_singleton] at h₁ h₂
    rcases h₁ with rfl|rfl <;> rcases h₂ with e|e <;> contradiction

theorem two_together (hx : Z.Isolated r j X) (hy : Z.Isolated r k Y) (hj : j ≠ k) :
    Z.Side r (Ends.xorSet X Y) := by
  have hp : Z.ports r = {j,k} := by
    have hu : ({j,k} : Finset E) ⊆ Z.ports r :=
      insert_subset hx.one.1 (singleton_subset_iff.mpr hy.one.1)
    have h₁ := Z.port_count r
    exact (eq_of_subset_of_card_le hu (by rw [card_pair hj]; omega)).symm
  refine ⟨union_subset (sdiff_subset.trans hx.sub) (sdiff_subset.trans hy.sub),?_⟩
  intro t u h
  simp only [Ends.xorSet,mem_union,mem_sdiff,hx.tip h,hy.tip h]
  by_cases eq : t=r
  · subst t
    rw [hp,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [hj,Ne.symm hj]
  simp [eq]

theorem Side.guard (ha : Z.Side r S) (hb : Z.Side (!r) T) :
    Z.Side r (S \ T) ∧ Z.Side (!r) (T \ S) := by
  refine ⟨⟨sdiff_subset.trans ha.1,?_⟩,⟨sdiff_subset.trans hb.1,?_⟩⟩ <;>
    intro t u hu <;> rw [mem_sdiff,ha.2 _ _ hu,hb.2 _ _ hu] <;>
    cases t <;> cases r <;> decide

theorem conflict (c : Code G v)
    (hv : Z.Isolated r i S) (hs : Z.along S = {a,b}) (hn : a ≠ b)
    (hx : Z.Isolated (!r) j X) (hy : Z.Isolated (!r) k Y) (hj : j ≠ k)
    (dx : (Z.along X).card = 2) (dy : (Z.along Y).card = 2)
    (ha : a ∈ Z.along X) (hb : b ∈ Z.along Y) {e : E} (he : Z.High e) : False := by
  have hdis := separate_contacts c hv hs hn hx hy hj dx dy ha hb
  let U := Ends.xorSet X Y
  have hu : Z.along U = Z.along X ∪ Z.along Y := xor_disjoint hdis
  have hX : Z.along X ⊆ Z.along U := by rw [hu]; exact subset_union_left
  have hV : Z.along S ⊆ Z.along U := by
    rw [hs,hu]
    exact insert_subset (mem_union_left _ ha) (singleton_subset_iff.mpr (mem_union_right _ hb))
  have hc : (Z.along U).card = 4 := by rw [hu,card_union_of_disjoint hdis,dx,dy]
  obtain ⟨W,hW,hc',_⟩ := he
  have hq : ∃ Q,Z.Side r Q ∧ (Z.along Q).card=3 := by
    cases r
    · exact ⟨W,hW.front,hc'⟩
    exact ⟨_,hW.front.other c,by rw [Z.along_flip,hc']⟩
  obtain ⟨Q,hQ,hq⟩ := hq
  have hsides := hQ.guard (two_together hx hy hj)
  have h₁ : 4 ≤ (Z.along (Q \ U)).card := by
    apply divided_side c hsides.1 hv.one
    intro l hl g
    have hz := G.mem_cut.mp (mem_along.mp (hV hl)).2
    exact hz (iff_of_false (mem_sdiff.mp g.1).2 (mem_sdiff.mp g.2).2)
  have h₂ : 4 ≤ (Z.along (U \ Q)).card := by
    apply divided_side c hsides.2 hx.one
    intro l hl g
    have hz := G.mem_cut.mp (mem_along.mp (hX hl)).2
    exact hz (iff_of_true (mem_sdiff.mp g.1).1 (mem_sdiff.mp g.2).1)
  have h := Z.count_difference Q U
  omega

end
end R65.Rate.Graph.Zone
