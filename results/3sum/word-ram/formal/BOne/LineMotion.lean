import BOne.LineBasis
import BOne.AxisCellGain

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 800000
open scoped Classical Topology
namespace BOne.Line
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter

open Finset
namespace Basis
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X}
  (E : Basis T) (h : CATZero X) (A : Prices.Atlas K X) {S : Finset X}

theorem vector_add (r s : ℝ) :
    T.add h (E.vector r) (E.vector s) = E.vector (r+s) := by
  apply Axis.ext T
  intro z
  rw [(E.horizontal r).dot h,E.signed,E.signed,E.signed,add_mul]

theorem at_vector (t r : ℝ) :
    E.atPoint h t (E.vector r) = E.vector (t+r) := E.vector_add h t r

theorem combine (t r : ℝ) (x : X) :
    E.atPoint h t (E.atPoint h r x) = E.atPoint h (t+r) x := by
  rw [atPoint,atPoint,(E.horizontal t).assoc h (E.horizontal r),E.vector_add h,atPoint]

theorem at_base (r : ℝ) : E.atPoint h r T.vertex = E.vector r := T.add_vertex h _
theorem base_at (x : X) : E.atPoint h 0 x = x := by
  rw [atPoint,E.zero,T.add_comm,T.add_vertex]
theorem rev_vec (r : ℝ) : E.rev.vector r = E.vector (-r) := by
  apply Axis.ext T
  intro z
  rw [E.rev.signed,E.signed]
  change r*T.pairing E.dn z = -r*T.pairing E.up z
  linarith only [congrArg (fun q => r*q) (E.split z)]
theorem rev_coord (x : X) : E.rev.coord x = -E.coord x := by
  change T.pairing E.dn x = -T.pairing E.up x
  linarith only [E.split x]

theorem at_scale (x : X) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    T.scale t (E.atPoint h r x) = E.atPoint h (t*r) (T.scale t x) := by
  rw [atPoint,(E.horizontal r).scale_add h x ht,E.scale ht,atPoint]

def trail (S : Finset X) (t : ℝ) := insert T.vertex (S.image (E.atPoint h (-t)))
def ticket (S : Finset X) (t : ℝ) := Diagonal.cost A (insert (E.vector t) S)

include h in
theorem paid (hs : T.vertex ∈ S) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    E.ticket A S (t+r) = Diagonal.cost A (insert (E.vector r) (E.trail h S t)) := by
  have eq : 0 ≤ t+r := by positivity
  have hi : Diagonal.cost A (insert (E.vector t) (insert (E.vector (t+r)) S)) =
      E.ticket A S (t+r) := by
    rcases ht.eq_or_lt with h0|h0
    · rw [←h0,E.zero,insert_eq_of_mem (mem_insert_of_mem hs)]
      rfl
    rw [ticket,vector,vector,ite_eq_left ht,ite_eq_left eq]
    exact absorb_segment A (mem_insert_of_mem hs) E.up h0 (le_add_of_nonneg_right hr) (mem_insert_self ..)
  rw [←hi,insert_comm,←tr A h (E.horizontal (-t)),image_insert,image_insert,
    E.vector_add h,E.vector_add h,neg_add_cancel,show -t+(t+r)=r by ring,E.zero]
  rfl

theorem continuous (disc : Disciplined A) (S : Finset X) :
    Continuous (E.ticket A S) := by
  suffices LipschitzWith 1 (E.ticket A S) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq,NNReal.coe_one,one_mul,Real.dist_eq,abs_sub_le_iff]
  exact ⟨(Axis.transport A disc S (E.vector a) (E.vector b)).trans_eq (E.segment a b),
    (Axis.transport A disc S (E.vector b) (E.vector a)).trans_eq
      ((E.segment b a).trans (abs_sub_comm _ _))⟩

theorem right (hom : Homogeneous T A) (disc : Disciplined A) (hs : T.vertex ∈ S)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (E.ticket A S) (J A T (E.trail h S t) E.up) (Set.Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
  have hr := Axis.derivative A T hom disc
    (show T.vertex ∈ E.trail h S t from mem_insert_self ..) E.up
  have ht' : Tendsto (fun u => u-t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [sub_self,id_eq] using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun u => u) (𝓝[>] t) (𝓝 t)).sub_const t)
    filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.mpr (show t < u from hu)
  refine (hr.comp ht').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu : t ≤ u := le_of_lt hu
  have he := E.paid h A hs ht (sub_nonneg.mpr hu)
  have h0 := E.paid h A hs ht le_rfl
  rw [show t+(u-t)=u by ring,vector,ite_eq_left (sub_nonneg.mpr hu)] at he
  rw [add_zero,E.zero,insert_eq_of_mem (show T.vertex ∈ E.trail h S t from mem_insert_self ..)] at h0
  simp only [Function.comp_apply,slope_def_field,he,h0,inc]

end Basis

end BOne.Line
