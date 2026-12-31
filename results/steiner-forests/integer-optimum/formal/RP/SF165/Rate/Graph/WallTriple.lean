import RP.SF165.Rate.Graph.Direction
import RP.SF165.Rate.Graph.BareTriple

/-! C18 quota, second alternative. A single wall forces a genuine pair
of non-bridges in one block. The isolated port is complementary to the
wall requester. An already designated wall can always be used. -/
namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {X E M : Type} [AddCommGroup M] [Module Bit M]
  [DecidableEq X] [DecidableEq E] [Fintype E] {G : Ends X E} {v : E → M}
  {h i j k u : E} {W : Submodule Bit M} {Ask : M → Prop} {p : Selection G h}

theorem Buddy.in_whole (hb : Buddy v h i) : v i ∈ whole v h :=
  row_mem _ (mem_rim.mpr (.inr hb))

theorem Code.wall_pair (c : Code G v) (hi : i ∉ rim v h) (hj : j ∉ rim v h)
    (hu : Buddy v h u) (he : v i + v j = v u) :
    v i ∉ whole v h ∧ v j ∉ whole v h ∧
    ∃ (Z : Zone G h) (r : Bool) (T : Finset X),Z.Isolated r u T ∧ Z.along T={i,j} := by
  have hij : i ≠ j := by
    intro hx
    subst j
    exact c.nonzero u (he.symm.trans (bits_add _))
  have hv : v i ∉ whole v h := by
    intro h₁
    have h₂ := (Zone.partners hu.in_whole he).mp h₁
    obtain ⟨f,_,hw,hd⟩ := c.toggle h
    have h₃ := hd i (mem_filter.mpr ⟨mem_univ _,hi,h₁⟩)
    have h₄ := hd j (mem_filter.mpr ⟨mem_univ _,hj,h₂⟩)
    have h₅ := congrArg f he
    rw [map_add,h₃,h₄,hw _ hu,zero_add] at h₅
    exact zero_ne_one h₅
  refine ⟨hv,(Zone.partners hu.in_whole he).not.mp hv,?_⟩
  obtain ⟨Z,hZ⟩ := Zone.exists_block c hi
  have hx : v u ∈ Z.far v := Z.whole_le c hu.in_whole
  have hZ' : j ∈ Z.inside := by
    by_contra hn
    have hy : v j ∈ Z.far v := row_mem v (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    exact hv ((Zone.far_iff c hZ).mp ((Zone.partners hx he).mpr hy))
  have hs : ({i,j} : Finset E) ⊆ Z.inside :=
    insert_subset hZ (singleton_subset_iff.mpr hZ')
  have ht : ∑ e ∈ ({i,j} : Finset E),v e = v u := (sum_pair hij).trans he
  obtain ⟨S,hS,hc⟩ := Zone.inner_cut c hs (ht.symm ▸ hx)
  obtain ⟨r,T,hT,eq⟩ := Zone.isolate_direction c hS hu (by rw [hc,ht])
  exact ⟨Z,r,T,hT,eq.trans hc⟩

def Joint (G : Ends X E) (v : E → M) (h : E) (W : Submodule Bit M)
    (p : Selection G h) (e : E) := v e ∉ whole v h ∧ Admissible G h v W p e

theorem Strong.joint (hs : Strong G h i) (c : Code G v) : Joint G v h W p i :=
  ⟨hs.outside c,hs.admitted⟩

theorem Code.single_wall (c : Code G v) (hw : v h ∈ W) (ho : Orders G v h W Ask p)
    (hi : i ∉ rim v h) (hj : j ∉ rim v h) (hk : Buddy v h k)
    (he : v i + v j + v k = v h) (ha : v k ∈ W ∨ Ask (v k)) :
    Joint G v h W p i ∧ Joint G v h W p j := by
  obtain ⟨u,hu⟩ := hk
  have hs : v i+v j=v u := add_right_cancel (he.trans ((add_comm ..).trans hu).symm)
  have hij : i ≠ j := by
    intro hx;subst j
    exact c.nonzero u (hs.symm.trans (bits_add _))
  obtain ⟨h₁,h₂,Z,r,T,ht,hg⟩ := c.wall_pair hi hj ⟨k,(add_comm ..).trans hu⟩ hs
  have hf := ho.usable hw hu ht.one.1 ha
  have hm : (Z.along T).card=2 := by rw [hg,card_pair hij]
  exact ⟨⟨h₁,Z,.inr ⟨r,u,T,hf,ht,hm,by rw [hg];simp⟩⟩,
    ⟨h₂,Z,.inr ⟨r,u,T,hf,ht,hm,by rw [hg];simp⟩⟩⟩

end
end R65.Rate.Graph
