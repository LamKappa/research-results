import RP.SF165.Rate.Graph.Reserve

namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M N : Type} [AddCommGroup M] [Module Bit M] [AddCommGroup N] [Module Bit N]
  [DecidableEq V] [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M}
  {h g i : E} {W : Submodule Bit M} {l : M →ₗ[Bit] Bit}

def Free (v : E → M) (h : E) (W : Submodule Bit M) (i : E) :=
  Buddy v h i ∧ v i ∉ W

def FreeBridge (v : E → M) (h : E) (W : Submodule Bit M) (g : E) :=
  g ∈ spine v h ∧ ∃ i j,Free v h W i ∧ Free v h W j ∧ v g = v i+v j

theorem Zone.unassigned {Z : Zone G h} (c : Code G v) (hg : Z.Bridge v g)
    (hl : ∀ r,∀ i ∈ Z.ports r,v i ∉ W) : FreeBridge v h W g := by
  have hx {r : Bool} {e} (h₀ : e ∈ Z.ports r) (hn : e ≠ h) : Free v h W e := by
    obtain ⟨k,_,_,hk⟩ := port_partner c h₀ hn
    exact ⟨⟨k,hk⟩,hl _ _ h₀⟩
  obtain ⟨i,hi,j,hj,hn,hn',he⟩ := bridge_pair c hg
  exact ⟨c.spine_iff.mpr ⟨Z,hg⟩,i,j,hx hi hn,hx hj hn',he⟩

omit [Fintype E] [DecidableEq E] in
theorem Free.switch (hw : v h ∈ W) (hi : Free v h W i) :
    ∃ j,Free v h W j ∧ v i+v j=v h := by
  obtain ⟨⟨j,hj⟩,hn⟩ := hi
  exact ⟨j,⟨⟨i,(add_comm ..).trans hj⟩,(Zone.partners hw hj).not.mp hn⟩,hj⟩

theorem Free.in_reserve (hi : Free v h W i) (hl : l (v i)=0) :
    v i ∈ reserved v h W l :=
  row_mem v (mem_filter.mpr ⟨mem_rim.mpr (.inr hi.1),hi.2,hl⟩)

theorem complement_dark (hw : v h ∈ W) (hl : Aligned v h l) (hi : Free v h W i)
    (ht : l (v i)=1) : v h+v i ∈ reserved v h W l := by
  obtain ⟨j,hj,hs⟩ := hi.switch hw
  have hu : l (v j)=0 := by
    have hm := congrArg l hs
    rw [map_add,ht,hl.1] at hm
    exact add_left_cancel (hm.trans (add_zero _).symm)
  rw [← hs,add_comm (v i+v j),add_self_cancel]
  exact hj.in_reserve hu

theorem bridge_dark (hw : v h ∈ W) (hl : Aligned v h l) (hg : FreeBridge v h W g) :
    v g ∈ reserved v h W l := by
  obtain ⟨h₀,i,j,hi,hj,he⟩ := hg
  have hx := hl.2 g h₀
  rw [he,map_add,opposite] at hx
  rw [he]
  rcases bit_cases (l (v j)) with h₁|h₁
  · exact add_mem (hi.in_reserve (hx.trans h₁)) (hj.in_reserve h₁)
  have hh := (reserved v h W l).add_mem
    (complement_dark hw hl hi (hx.trans h₁)) (complement_dark hw hl hj h₁)
  rwa [add_add_add_comm,bits_add,zero_add] at hh

theorem free_nonzero {f : M →ₗ[Bit] N} (hw : v h ∈ W) (hl : Aligned v h l)
    (hi : Free v h W i) (hh : f (v h) ≠ 0) (hz : ∀ x ∈ reserved v h W l,f x=0) :
    f (v i) ≠ 0 ↔ l (v i)=1 := by
  constructor
  · exact fun hn => (bit_cases _).resolve_left fun he => hn (hz _ (hi.in_reserve he))
  intro he hf
  have h' := hz _ (complement_dark hw hl hi he)
  rw [map_add,hf,add_zero] at h'
  exact hh h'

end
end R65.Rate.Graph
