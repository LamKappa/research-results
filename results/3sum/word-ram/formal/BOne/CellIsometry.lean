import BOne.CellPatch

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

open Planar WithLp
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable {h : CATZero X} {x y : X} {p q : Plane}

namespace Realization
variable (R : Realization T h x y p q)

def map (H : Frame T E) (u : Planar.Product E) :=
  H.place h u.fst (R.act u.snd)

theorem base : R.act 0 = T.vertex := by
  simpa [arc,sector,T.scale_zero] using
    R.eval 0 0 le_rfl ⟨le_rfl,zero_le_one⟩

theorem left : R.act p=x := by
  simpa [arc,along,sector,T.scale_one,(h.segment_spec x y).1] using
    R.eval 1 0 zero_le_one ⟨le_rfl,zero_le_one⟩

theorem right : R.act q=y := by
  simpa [arc,along,sector,T.scale_one,(h.segment_spec x y).2.1] using
    R.eval 1 1 zero_le_one ⟨zero_le_one,le_rfl⟩

theorem horizon (H : Frame T E) (u : E) :
    R.map H (join u 0) = H.emb u := by
  change H.place h u (R.act 0) = _
  rw [R.base,H.at_vertex]

theorem apex (H : Frame T E) : R.map H 0 = T.vertex := by
  change H.place h 0 (R.act 0) = _
  rw [H.origin,R.base]

theorem tip_left (H : Frame T E) (u : E) :
    R.map H (join u p) = H.place h u x := by
  change H.place h u (R.act p) = _
  rw [R.left]

theorem tip_right (H : Frame T E) (u : E) :
    R.map H (join u q) = H.place h u y := by
  change H.place h u (R.act q) = _
  rw [R.right]

theorem vert {H : Frame T E} (hx : H.Vert x) (hy : H.Vert y) {u : Plane}
    (hu : u ∈ wedge p q) : H.Vert (R.act u) := by
  obtain ⟨r,s,hr,hs,rfl⟩ := hu
  rw [R.eval _ _ hr hs]
  exact orthogonal h hx hy hr hs

theorem length (match' : Match T x y p q) {u v : Plane} (hu : u ∈ wedge p q)
    (hv : v ∈ wedge p q) : dist (R.act u) (R.act v)=dist u v := by
  obtain ⟨r,s,hr,hs,rfl⟩ := hu
  obtain ⟨t,w,ht,hw,rfl⟩ := hv
  rw [R.eval _ _ hr hs,R.eval _ _ ht hw,match'.arc_dist h hr hs ht hw]

theorem iso {H : Frame T E} (hx : H.Vert x) (hy : H.Vert y) (match' : Match T x y p q)
    {u v : Planar.Product E} (hu : u ∈ patch E p q) (hv : v ∈ patch E p q) :
    dist (R.map H u) (R.map H v) = dist u v := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [map,map,H.distance h _ _ (R.vert hx hy hu) (R.vert hx hy hv),R.length match' hu hv,
    dist_eq_norm,dist_eq_norm,dist_eq_norm u v,prod_norm_sq_eq_of_L2 (u-v),sub_fst,sub_snd]

theorem hom {H : Frame T E} (hx : H.Vert x) (hy : H.Vert y) (match' : Match T x y p q)
    {u : Planar.Product E} (hu : u ∈ patch E p q) {r : ℝ} (hr : 0 ≤ r) :
    R.map H (r • u) = T.scale r (R.map H u) := by
  have h0 : (0:Planar.Product E) ∈ patch E p q := wedge_zero
  have h1 : dist T.vertex (R.map H u) = ‖u‖ := by
    rw [←R.apex H,R.iso hx hy match' h0 hu,dist_zero_left]
  have h2 : dist T.vertex (R.map H (r • u)) = r*‖u‖ := by
    rw [←R.apex H,R.iso hx hy match' h0 (patch_scale hu hr),dist_zero_left,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hr]
  have h3 : dist (R.map H (r • u)) (R.map H u) = |r-1| * ‖u‖ := by
    rw [R.iso hx hy match' (patch_scale hu hr) hu,dist_eq_norm,show r • u - u = (r-1) • u by module,
      norm_smul,Real.norm_eq_abs]
  apply Axis.test T
  rw [T.normSq_scale hr,T.pairing_scale_right hr,ConeData.pairing]
  unfold ConeData.normSq
  rw [h1,h2,h3,mul_pow _ ‖u‖,mul_pow |r-1|,sq_abs]
  exact le_of_eq (by ring)

end Realization

end BOne.Cell
