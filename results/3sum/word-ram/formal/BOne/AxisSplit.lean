import BOne.AxisDerivative

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! Splitting a directional slope at an arbitrary horizontal sign
test. The slope with both signs present vanishes by the quadratic
semiperimeter error. -/
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X} (h : CATZero X)
    (A : Prices.Atlas K X) {S : Finset X} {x y : X}

theorem radius_eq (e : ∀ z, T.pairing x z + T.pairing y z = 0) :
    dist T.vertex y = dist T.vertex x :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (opposites e).1.symm

theorem quad (e : ∀ z, T.pairing x z + T.pairing y z = 0)
    (disc : Disciplined A) (u : X) {r : ℝ} (hr : 0 < r) :
    inc A {T.scale r x,T.scale r y} u * (r*dist T.vertex x) ≤ T.normSq u := by
  obtain ⟨eq,hxy⟩ := opposites e
  have he : dist x y = 2*dist T.vertex x := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [T.dist_sq,←eq,hxy,mul_pow]
    change _ = 2^2*T.normSq x
    ring
  obtain ⟨P,hP⟩ := disc
  have ht := P.triangle u (T.scale r x) (T.scale r y)
  unfold inc
  rw [hP,distance T hr.le,he] at ht
  rw [Diagonal.pair,distance T hr.le,he]
  have h1 := T.dist_sq (T.scale r x) u
  have h2 := T.dist_sq (T.scale r y) u
  rw [dist_comm _ u,T.normSq_scale hr.le,T.pairing_scale_left hr.le] at h1
  rw [T.normSq_scale hr.le,T.pairing_scale_left hr.le,←eq] at h2
  have hx : T.normSq x = dist T.vertex x^2 := rfl
  have hg := e u
  have hd : 0 ≤ dist T.vertex x := dist_nonneg
  have h0 := mul_le_mul_of_nonneg_left ht (mul_nonneg hr.le hd)
  linarith only [h0,h1,h2,congrArg (fun t => r^2*t) hx,congrArg (fun t => r*t) hg,
    sq_nonneg (dist u (T.scale r x)-r*dist T.vertex x),
    sq_nonneg (dist (T.scale r y) u-r*dist T.vertex x),T.normSq_nonneg u]

theorem both_zero (e : ∀ z, T.pairing x z + T.pairing y z = 0)
    (disc : Disciplined A) (hx : 0 < dist T.vertex x) (u : X) :
    J A T (insert x (insert y S)) u = 0 := by
  apply le_antisymm _ (jnonneg A T _ _)
  by_contra! bad
  let r := (T.normSq u+1)/(J A T (insert x (insert y S)) u * dist T.vertex x)
  have h0 := T.normSq_nonneg u
  have hr : 0 < r := by unfold r;positivity
  have hl := below A T (insert x (insert y S)) u hr
  rw [image_insert,image_insert] at hl
  have q := dec A disc (insert_nonempty (T.scale r x) {T.scale r y})
    (show ({T.scale r x,T.scale r y} : Finset X) ⊆
      insert (T.scale r x) (insert (T.scale r y) (S.image (T.scale r))) by
        simp [Finset.insert_subset_iff]) u
  have hd := (mul_le_mul_of_nonneg_right (hl.trans q)
    (mul_nonneg hr.le hx.le)).trans (quad A e disc u hr)
  rw [show J A T (insert x (insert y S)) u*(r*dist T.vertex x) = T.normSq u+1 by
    unfold r;field_simp] at hd
  linarith

include h in
theorem cut (e : ∀ z, T.pairing x z + T.pairing y z = 0) (hx : 0 < dist T.vertex x)
    (hom : Homogeneous T A) (disc : Disciplined A) (hs : T.vertex ∈ S) (u : X) :
    J A T (insert x S) u + J A T (insert y S) u = J A T S u := by
  have h1 := (derivative A T hom disc (mem_insert_of_mem (b:=x) hs) u).add
    (derivative A T hom disc (mem_insert_of_mem (b:=y) hs) u)
  have h2 := (derivative A T hom disc (mem_insert_of_mem (b:=x)
    (mem_insert_of_mem (b:=y) hs)) u).add (derivative A T hom disc hs u)
  rw [both_zero A e disc hx u,zero_add] at h2
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 (Eventually.of_forall fun t => ?_)
  have l := opposite h A e disc (mem_insert_of_mem (b:=T.scale t u) hs)
  have r := opposite h A e disc hs
  simp only [inc,←add_div]
  rw [insert_comm x (T.scale t u),insert_comm y (T.scale t u),insert_comm x (T.scale t u)] at l
  exact congrArg (fun v => v/t) (by linarith only [l,r])

end BOne.Axis
