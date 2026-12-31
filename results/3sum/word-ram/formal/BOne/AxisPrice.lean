import BOne.AxisCore
import BOne.ConeLaw

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Filter Finset Radial

/-! Horizontal translation preserves the price of every finite
configuration. Uniform boundedness of a translated diagonal is enough. -/
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X}
  (h : CATZero X) {x y : X}

theorem Horizontal.join (hx : Horizontal T x) (z : X) :
    dist z (T.add h x z) = dist T.vertex x := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [T.dist_sq z, T.normSq_add,T.pairing_comm z _,hx.dot h,T.pairing_self]
  change _ = T.normSq x
  ring

theorem Horizontal.moves (hx : Horizontal T x) (hy : Horizontal T y) (z : X) :
    dist (T.add h x z) (T.add h y z) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [T.dist_sq,T.normSq_add,T.normSq_add,hx.dot h,T.pairing_comm z _,hy.dot h,
    T.pairing_comm x (T.add h y z),hy.dot h,T.pairing_comm y x,
    T.pairing_comm z x,T.pairing_self,T.dist_sq x y]
  ring

theorem Horizontal.assoc (hx : Horizontal T x) (hy : Horizontal T y) (z : X) :
    T.add h x (T.add h y z) = T.add h (T.add h x y) z := by
  apply Axis.ext T
  intro a
  rw [hx.dot h,hy.dot h,(hx.add h hy).dot h,hx.dot h,add_assoc]

theorem Horizontal.scale_add (hx : Horizontal T x) (u : X) {r : ℝ} (hr : 0 ≤ r) :
    T.scale r (T.add h x u) = T.add h (T.scale r x) (T.scale r u) := by
  apply Axis.ext T
  intro a
  rw [T.pairing_scale_left hr,hx.dot h,(hx.mul hr).dot h,T.pairing_scale_left hr,
    T.pairing_scale_left hr,mul_add]

theorem Horizontal.translate_chord (hx : Horizontal T x)
    (z : X) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    dist z (T.add h x z) = r * dist z (T.add h (T.scale r⁻¹ x) z) ∧
    dist (T.add h x z) (T.add h (T.scale r⁻¹ x) z) =
      (1-r) * dist z (T.add h (T.scale r⁻¹ x) z) := by
  have hr' := inv_nonneg.mpr hr.le
  have ht : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hu
  rw [hx.join h,(hx.mul hr').join h,hx.moves h (hx.mul hr'),length T hr']
  have e := apart T zero_le_one hr' x
  rw [T.scale_one,abs_of_nonpos (sub_nonpos.mpr ht)] at e
  rw [e]
  constructor <;> field_simp
  ring

variable (A : Prices.Atlas K X)
theorem Horizontal.price_le (hx : Horizontal T x) {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (v : I → X) : A.price (T.add h x ∘ v) 2 ≤ A.price v 2 := by
  let C := ∑ i, dist T.vertex (v i)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := ((ht.const_sub 1).mul_const (A.price v 2)).add (ht.mul_const C)
  rw [sub_zero,one_mul,zero_mul,add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with r hr hu
  have hr : 0 < r := hr
  have hu : r ≤ 1 := le_of_lt hu
  let u := T.scale r⁻¹ x
  let w := T.add h u ∘ v
  have hm := A.label_move w (fun _ => u)
  rw [A.collapsed (fun _ : I => u) (fun _ _ => dist_self _),sub_zero] at hm
  have hw : A.price w 2 ≤ C := by
    apply (le_abs_self _).trans (hm.trans_eq _)
    refine sum_congr rfl (fun i _ => ?_)
    have q := (hx.mul (inv_nonneg.mpr hr.le)).iso h
    have eq : dist (w i) u = dist (v i) T.vertex := by
      have h1 := q.dist_eq (v i) T.vertex
      rw [T.add_vertex] at h1
      exact h1
    exact eq.trans (dist_comm _ _)
  have he := A.chord (x:=v) (y:=w) (z:=T.add h x ∘ v) hr.le hu
    (fun i => (hx.translate_chord h (v i) hr hu).1)
    (fun i => (hx.translate_chord h (v i) hr hu).2) 2
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hr.le))

theorem Horizontal.price (hx : Horizontal T x) {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (v : I → X) : A.price (T.add h x ∘ v) 2 = A.price v 2 := by
  apply le_antisymm (hx.price_le h A v)
  obtain ⟨y,hy⟩ := hx
  have he : Horizontal T y := ⟨x,fun z => by rw [add_comm,hy]⟩
  have hs := he.price_le h A (T.add h x ∘ v)
  rw [show T.add h y ∘ T.add h x ∘ v = v from funext (fun i => Horizontal.inverse h hy _)] at hs
  exact hs

end BOne.Axis
