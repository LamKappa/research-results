import BOne.AxisSend

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Filter Finset Radial

/-! The old horizontal directions survive the return. -/
open TangentCone
variable {X : Type} [MetricSpace X] {T : ConeData X} (h : CATZero X) (p : X)
  {x y : X}

theorem Horizontal.chord (hx : Horizontal T x) (w : X) :
    Axis.chord p (T.add h x p) w = T.pairing x w - T.pairing x p := by
  rw [Axis.chord,hx.join h,T.dist_sq p w,T.dist_sq (T.add h x p) w,
    T.normSq_add,hx.dot h]
  change (T.normSq x+_ - _) / 2 = _
  ring

theorem Horizontal.line (e : ∀ z, T.pairing x z+T.pairing y z=0) :
    Pole p (T.add h x p) (T.add h y p) := by
  have hx : Horizontal T x := ⟨y,e⟩
  have hy : Horizontal T y := ⟨x,fun z => (add_comm _ _).trans (e z)⟩
  obtain ⟨eq,neg⟩ := opposites e
  refine ⟨?_,?_,fun z => ?_⟩
  · rw [hx.join h,hy.join h]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp eq
  · rw [hx.moves h hy,hx.join h]
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [T.dist_sq,neg,←eq,mul_pow]
    change _ = 2^2*T.normSq x
    ring
  rw [hx.chord h,hy.chord h]
  linarith only [e z,e p]

theorem Horizontal.transport (hx : Horizontal T x) :
    send T h p x = log h p (T.add h x p) := by
  have H := Horizontal.line h p hx.choose_spec
  have hh := H.central h
  apply Axis.test (coneData h p)
  rw [send_norm,normSq_log,hx.join h]
  have h1 := H.exact h x
  have h2 := H.exact h (T.scale 2 p)
  rw [hx.chord h,T.pairing_self] at h1
  rw [hx.chord h,T.pairing_scale_right (show (0:ℝ) ≤ 2 by norm_num)] at h2
  rw [ConeData.pairing_comm _ (send T h p _),send,Function.comp_apply,
    hh.linear (Geom.tangentCAT h p),axis,h1,h2]
  change T.normSq x+T.normSq x ≤ _
  exact le_of_eq (by ring)

theorem Horizontal.send (hx : Horizontal T x) :
    Horizontal (coneData h p) (Axis.send T h p x) := by
  rw [hx.transport h p]
  exact (Horizontal.line h p hx.choose_spec).central h

theorem Horizontal.send_exact (hx : Horizontal T x) (z : X) :
    (coneData h p).pairing (Axis.send T h p x) (Axis.send T h p z) = T.pairing x z := by
  have he := (Horizontal.line h p hx.choose_spec).exact h z
  have hv := send_dot T h p x
  rw [hx.transport h p] at hv ⊢
  rw [hx.chord h p] at he
  rw [Axis.send,Function.comp_apply,(Horizontal.line h p hx.choose_spec).central h |>.linear
    (Geom.tangentCAT h p),he,ConeData.pairing_comm _ _ (axis T h p),hv,T.pairing_comm p x]
  ring

theorem Horizontal.send_add (hx : Horizontal T x) (z : X) :
    Axis.send T h p (T.add h x z) =
      (coneData h p).add (Geom.tangentCAT h p) (Axis.send T h p x) (Axis.send T h p z) := by
  apply Axis.test (coneData h p)
  rw [send_norm,(coneData h p).normSq_add,send_norm,send_norm,
    (coneData h p).pairing_comm _ ((coneData h p).add _ _ _),
    (hx.send h p).dot (Geom.tangentCAT h p),
    (coneData h p).pairing_comm (Axis.send T h p z) (Axis.send T h p (T.add h x z)),
    hx.send_exact h p,hx.send_exact h p,T.normSq_add,T.pairing_add_left]
  have he := send_pair T h p (T.add h x z) z
  rw [hx.dot h,T.pairing_self] at he
  linarith only [he]

end BOne.Axis
