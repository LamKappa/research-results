import RP.SF165.Rate.Graph.Base

namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M]
    [DecidableEq V] [Fintype E] {v : E → M}

namespace Ends
def rename (G : Ends V E) (f : V → V) : Ends V E := ⟨f ∘ G.a,f ∘ G.b⟩

theorem rename_verts (G : Ends V E) (f : V → V) :
    (G.rename f).verts = G.verts.image f := by
  simp [verts,rename,image_union,image_image]

def fold (x y : V) (v : V) := if v=y then x else v

theorem merge_codes {G : Ends V E} (h : PotentialCode v G.a G.b) {S : Finset V}
    (hc : G.cut S = ∅) {x y : V} (hx : x ∉ S) (hy : y ∈ S) :
    PotentialCode v (G.rename (fold x y)).a (G.rename (fold x y)).b := by
  refine ⟨fun t => h.forward (t ∘ fold x y),?_⟩
  intro w hw
  obtain ⟨t,he⟩ := h.backward w hw
  let u := fun z => t z + if z ∈ S then t x - t y else 0
  have hf (z) : u (fold x y z) = u z := by
    by_cases hz : z=y
    · subst z; simp [fold,u,hx,hy]
    simp [fold,hz]
  refine ⟨u,?_⟩
  intro i
  change w i = u (fold x y (G.a i)) - u (fold x y (G.b i))
  have hn := G.outside.mp (show i ∉ G.cut S by simp [hc])
  rw [he i,hf,hf]
  simp only [u,hn,add_sub_add_right_eq_sub]

theorem merge_smaller (G : Ends V E) {x y : V} (hx : x ∈ G.verts) (hy : y ∈ G.verts)
    (he : x ≠ y) :
    (G.rename (fold x y)).verts.card < G.verts.card := by
  rw [rename_verts]
  refine lt_of_le_of_lt (card_le_card ?_) (card_erase_lt_of_mem hy)
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  by_cases eq : z=y
  · simp [fold,eq,hx,he]
  simp [fold,eq,hz]

theorem bad_component (G : Ends V E) (hn : ¬G.Connected) :
    ∃ S : Finset V, G.cut S = ∅ ∧
      ∃ x ∈ G.verts, ∃ y ∈ G.verts, x ∉ S ∧ y ∈ S := by
  unfold Connected at hn
  push Not at hn
  obtain ⟨S,hc,x,hx,y,hy,he⟩ := hn
  by_cases hm : x ∈ S
  · exact ⟨S,hc,y,hy,x,hx,by tauto⟩
  exact ⟨S,hc,x,hx,y,hy,by tauto⟩

theorem coalesce (G : Ends V E) (hc : PotentialCode v G.a G.b) :
    ∃ H : Ends V E, PotentialCode v H.a H.b ∧ H.Connected := by
  by_cases h : G.Connected
  · exact ⟨G,hc,h⟩
  obtain ⟨S,hs,x,hx,y,hy,hx',hy'⟩ := G.bad_component h
  exact coalesce (G.rename (fold x y)) (merge_codes hc hs hx' hy')
termination_by G.verts.card
decreasing_by exact G.merge_smaller hx hy (fun he => hx' (he ▸ hy'))

end Ends
end
end R65.Rate.Graph
