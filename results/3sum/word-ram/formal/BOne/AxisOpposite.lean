import BOne.AxisStrip

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! The opposite-point identity. With the origin among the old
points, opposite horizontal insertions do not interact. -/
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X} (h : CATZero X)
    (A : Prices.Atlas K X) {S : Finset X} {x y : X}

theorem Horizontal.strip (hx : Horizontal T x) (disc : Disciplined A) (hs : S.Nonempty) :
    Diagonal.cost A (S ∪ S.image (T.add h x)) = Diagonal.cost A S + dist T.vertex x :=
  le_antisymm (hx.strip_upper h A disc hs) (hx.strip_lower h A disc hs)

include h in
theorem opposite (e : ∀ z, T.pairing x z + T.pairing y z=0) (disc : Disciplined A)
    (hs : T.vertex ∈ S) :
    Diagonal.cost A (insert x (insert y S)) + Diagonal.cost A S =
    Diagonal.cost A (insert x S) + Diagonal.cost A (insert y S) := by
  have hn : S.Nonempty := ⟨_,hs⟩
  have hy : Horizontal T y := ⟨x,fun z => (add_comm _ _).trans (e z)⟩
  have eq : T.add h y x=T.vertex := T.add_opposite h (opposites e).symm
  have h1 := hy.strip h A disc hn
  have h2 := hy.strip h A disc (insert_nonempty x S)
  obtain ⟨P,hP⟩ := disc
  apply le_antisymm
  · have hh := P.join (A:=insert x S) (B:=insert y S) hn (subset_insert _ _) (subset_insert _ _)
    rwa [hP,insert_union,union_insert,union_idempotent] at hh
  have hu : insert y S ⊆ S ∪ S.image (T.add h y) := by
    rw [insert_subset_iff]
    refine ⟨mem_union_right _ ?_,subset_union_left⟩
    simpa using mem_image_of_mem (T.add h y) hs
  let V := S ∪ S.image (T.add h y)
  have hb := P.join (A:=V) (B:=insert x (insert y S)) (insert_nonempty y S) hu
    (subset_insert _ _)
  have hf : (insert x S) ∪ (insert x S).image (T.add h y) ⊆ V ∪ insert x (insert y S) := by
    rw [image_insert,eq]
    refine union_subset ?_ ?_
    · exact Subset.trans (insert_subset_insert x (subset_insert y S)) subset_union_right
    exact insert_subset_iff.mpr ⟨mem_union_left _ (mem_union_left _ hs),
      Subset.trans subset_union_right subset_union_left⟩
  have hc := P.mono hf
  unfold V at hb hc
  rw [hP] at hb hc
  linarith only [hc,hb,h1,h2]

end BOne.Axis
