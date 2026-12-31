import RP.SF165.Rate.Graph.Border

namespace R65.Rate.Graph.Zone
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e : E}
  {Z : Zone G h} {S : Finset V}

theorem center_flag (hs : S ⊆ Z.nodes) (r : Bool) :
    flag (Z.attached r S) h = flag S (if r then G.b h else G.a h) := by
  cases r
  · by_cases hm : G.a h ∈ S
    · simp [flag,Z.leftH,tip,hm,hs hm]
    simp [flag,tip,hm]
  by_cases hm : G.b h ∈ S
  · simp [flag,Z.rightH,tip,hm,hs hm]
  simp [flag,tip,hm]

theorem left_cross (hs : S ⊆ Z.nodes) (he : e ≠ h) (hc : e ∈ G.cut Z.L) :
    e ∈ G.cut S ↔ e ∈ Z.attached false S := by
  have hcut := G.mem_cut.mp hc
  have ha (x : V) (hx : x ∈ Z.L) : x ∉ S := fun h => (mem_nodes.mp (hs h)).2 hx
  by_cases hm : G.a e ∈ Z.L
  · simp [he,Z.left_mem he,hc,tip,hm,ha _ hm]
  have ht : G.b e ∈ Z.L := by tauto
  simp [he,Z.left_mem he,hc,tip,hm,ha _ ht]

theorem right_cross (hs : S ⊆ Z.nodes) (he : e ≠ h) (hc : e ∈ G.cut Z.R) :
    e ∈ G.cut S ↔ e ∈ Z.attached true S := by
  have hcut := G.mem_cut.mp hc
  have ha (x : V) (hx : x ∉ Z.R) : x ∉ S := fun h => hx (mem_nodes.mp (hs h)).1
  by_cases hm : G.a e ∈ Z.R
  · have ht : G.b e ∉ Z.R := by tauto
    simp [he,Z.right_mem he,hc,tip,hm,ha _ ht]
  simp [he,Z.right_mem he,hc,tip,hm,ha _ hm]

theorem neutral (hs : S ⊆ Z.nodes) (he : e ≠ h) (hl : e ∉ G.cut Z.L) (hr : e ∉ G.cut Z.R)
    (hc : e ∈ G.cut S) : e ∈ Z.inside := by
  have hu : G.a e ∈ Z.nodes ↔ G.b e ∈ Z.nodes := by
    rw [mem_nodes,mem_nodes,G.outside.mp hl,G.outside.mp hr]
  have ht := G.mem_cut.mp hc
  by_cases a : G.a e ∈ S
  · exact mem_inside.mpr ⟨he,hs a,hu.mp (hs a)⟩
  have b : G.b e ∈ S := by tauto
  exact mem_inside.mpr ⟨he,hu.mpr (hs b),hs b⟩

theorem border_flag (c : Code G v) (hs : S ⊆ Z.nodes) :
    flag (G.cut S) = flag (Z.along S) + flag (Z.attached false S) + flag (Z.attached true S) := by
  funext i
  simp only [Pi.add_apply]
  rcases eq_or_ne i h with rfl|he
  · rw [G.cut_flag,center_flag hs,center_flag hs]
    have h₀ : flag (Z.along S) i = 0 := by simp [flag]
    rw [h₀,zero_add,bits_sub]
    rfl
  by_cases hl : i ∈ G.cut Z.L
  · have hr := Z.separate c he hl
    have hi : i ∉ Z.inside := fun h => inside_not c h
      (port_rim c ((Z.left_mem he).mpr hl))
    have h₁ : i ∉ Z.attached true S := fun h => hr ((Z.right_mem he).mp (mem_attached.mp h).1)
    simp only [flag,mem_along,left_cross hs he hl,hi,false_and,ite_false,h₁,zero_add,add_zero]
  by_cases hr : i ∈ G.cut Z.R
  · have hi : i ∉ Z.inside := fun h => inside_not c h
      (port_rim c ((Z.right_mem he).mpr hr))
    have h₁ : i ∉ Z.attached false S := fun h => hl ((Z.left_mem he).mp (mem_attached.mp h).1)
    simp only [flag,mem_along,right_cross hs he hr,hi,false_and,ite_false,h₁,zero_add]
  have h₁ : i ∉ Z.attached false S := fun h => hl ((Z.left_mem he).mp (mem_attached.mp h).1)
  have h₂ : i ∉ Z.attached true S := fun h => hr ((Z.right_mem he).mp (mem_attached.mp h).1)
  have eq : i ∈ Z.along S ↔ i ∈ G.cut S :=
    ⟨fun h => (mem_along.mp h).2,fun h => mem_along.mpr ⟨neutral hs he hl hr h,h⟩⟩
  simp only [flag,h₁,h₂,eq,ite_false,add_zero]

theorem border_le (c : Code G v) (hs : S ⊆ Z.nodes) :
    G.cut S ⊆ Z.along S ∪ Z.attached false S ∪ Z.attached true S := by
  intro i hi
  by_contra hn
  simp only [mem_union,not_or] at hn
  have he := congrFun (border_flag c hs) i
  simp only [Pi.add_apply,flag,hi,hn.1.1,hn.1.2,hn.2,ite_false,ite_true,zero_add] at he
  exact one_ne_zero he

theorem accounts (c : Code G v) (hs : S ⊆ Z.nodes) :
    ∑ i ∈ Z.along S, v i =
    (∑ i ∈ Z.attached false S, v i) + ∑ i ∈ Z.attached true S, v i := by
  have he := c.zero S
  rw [← combine_flag,border_flag c hs,map_add,map_add,combine_flag,combine_flag,combine_flag,
    add_assoc] at he
  exact opposite.mp he

theorem card_le (c : Code G v) (hs : S ⊆ Z.nodes) :
    (G.cut S).card ≤ (Z.along S).card + (Z.attached false S).card + (Z.attached true S).card :=
  (card_le_card (border_le c hs)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

end
end R65.Rate.Graph.Zone
