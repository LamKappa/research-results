import BOne.AxisDifference

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! Marks obtained by free insertion and positive dilation do not
change an insertion slope. Closure under addition is derived from
the midpoint rule and does not use associativity. -/
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X} (h : CATZero X)
    (A : Prices.Atlas K X) (disc : Disciplined A) (hom : Homogeneous T A)
    {S U : Finset X} (hs : T.vertex ∈ S)

include disc hs
theorem j_rad {z : X} (hz : z ∈ S) {r : ℝ} (hr : 0 ≤ r) (u : X) :
    J A T (insert (T.scale r z) S) u = J A T S u := by
  rcases hr.eq_or_lt with e|e
  · rw [←e,T.scale_zero,insert_eq_of_mem hs]
  refine le_antisymm (j_mono _ _ disc hs (subset_insert _ _) _)
    (j_aligned A T disc (mem_insert_of_mem hs) hs ?_ _)
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · refine ⟨r⁻¹,by positivity,?_⟩
    rwa [T.scale_mul (by positivity) e.le,inv_mul_cancel₀ e.ne',T.scale_one]
  exact ⟨1,one_pos,by rwa [T.scale_one]⟩

include hom
theorem j_free {z : X} (hz : Diagonal.cost A (insert z S) = Diagonal.cost A S)
    (u : X) : J A T (insert z S) u = J A T S u := by
  refine le_antisymm (j_mono _ _ disc hs (subset_insert _ _) _)
    (le_of_tendsto_of_tendsto (derivative A T hom disc hs _)
      (derivative A T hom disc (mem_insert_of_mem hs) _) ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold inc
  rw [hz]
  exact div_le_div_of_nonneg_right
    (sub_le_sub (Diagonal.mono_cost A (insert_subset_insert _ (subset_insert _ _))) le_rfl)
      (show 0 < t from ht).le

include h in
theorem j_add {x y : X} (hx : x ∈ S) (hy : y ∈ S) (u : X) :
    J A T (insert (T.add h x y) S) u = J A T S u := by
  have hm : Diagonal.cost A (insert (h.mid x y) S) = Diagonal.cost A S :=
    insert_free A hx hy (t:=1/2) (by norm_num) (by norm_num) _
      (by rw [h.dist_left_mid];ring) (by rw [h.dist_mid_right];ring)
  have hr := j_rad A disc (mem_insert_of_mem (b:=h.mid x y) hs) (mem_insert_self ..)
    (show (0:ℝ) ≤ 2 by norm_num) u
  rw [j_free A disc hom hs hm] at hr
  apply le_antisymm (j_mono A T disc hs (subset_insert _ _) _)
  rw [←hr]
  exact j_mono A T disc (mem_insert_of_mem hs) (insert_subset_insert _ (subset_insert _ _)) _

inductive Generated (T : ConeData X) (h : CATZero X) (S : Finset X) : X → Prop
  | base {x} : x ∈ S → Generated T h S x
  | scale {r x} : 0 ≤ r → Generated T h S x → Generated T h S (T.scale r x)
  | add {x y} : Generated T h S x → Generated T h S y → Generated T h S (T.add h x y)

theorem Generated.free {z : X} (he : Generated T h S z)
    (x : X) (U : Finset X) (hu : S ⊆ U) :
    J A T (insert z U) x = J A T U x := by
  induction he generalizing U with
  | base hz => rw [insert_eq_of_mem (hu hz)]
  | @scale r z hr _ ih =>
    have h1 := j_rad A disc (mem_insert_of_mem (b:=z) (hu hs)) (mem_insert_self z U) hr x
    rw [ih U hu] at h1
    refine le_antisymm (j_mono A T disc (hu hs) (subset_insert _ _) _) ?_
    rw [←h1]
    exact j_mono A T disc (mem_insert_of_mem (hu hs))
      (insert_subset_insert _ (subset_insert _ _)) _
  | @add z w _ _ ih iz =>
    have hh : S ⊆ insert w U := Subset.trans hu (subset_insert _ _)
    have h1 := j_add h A disc hom (mem_insert_of_mem (b:=z) (hh hs))
      (mem_insert_self z _) (mem_insert_of_mem (mem_insert_self w U)) x
    rw [ih _ hh,iz U hu] at h1
    refine le_antisymm (j_mono _ _ disc (hu hs) (subset_insert _ _) _) ?_
    rw [←h1]
    exact j_mono A T disc (mem_insert_of_mem (hu hs))
      (insert_subset_insert _ (Subset.trans (subset_insert _ _) (subset_insert _ _))) _

theorem j_generated (hu : T.vertex ∈ U) (gen : ∀ u ∈ U, Generated T h S u) (x : X) :
    J A T S x ≤ J A T U x := by
  have e : J A T (S∪U) x = J A T S x := by
    clear hu
    induction U using Finset.induction_on with
    | empty => simp
    | @insert y V _ ih =>
      rw [union_insert,(gen y (mem_insert_self _ _)).free h A disc hom hs x _ subset_union_left]
      exact ih (fun u hu => gen u (mem_insert_of_mem hu))
  rw [←e]
  exact j_mono A T disc hu subset_union_right _

end BOne.Axis
