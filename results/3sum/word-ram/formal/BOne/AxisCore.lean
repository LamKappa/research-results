import BOne.ConeRadial

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Filter Finset Radial

/-! A horizontal vector has an opposite which splits every pairing.
This gives an action by translations without a choice of coordinates
or a product decomposition of the ambient cone. -/
variable {X : Type} [MetricSpace X] (T : ConeData X) (h : CATZero X)

theorem ext {x y : X} (e : ∀ z, T.pairing x z = T.pairing y z) : x=y := by
  have e1 := e x
  have e2 := e y
  rw [T.pairing_self,T.pairing_comm y x] at e1
  rw [T.pairing_self] at e2
  have eq := T.dist_sq x y
  exact dist_eq_zero.mp (by nlinarith only [e1,e2,eq,dist_nonneg (x:=x) (y:=y)])

theorem test {x y : X} (e : T.normSq x + T.normSq y ≤ 2*T.pairing x y) : x=y := by
  have eq := T.dist_sq x y
  exact dist_eq_zero.mp (by nlinarith only [eq,e,dist_nonneg (x:=x) (y:=y)])

theorem upper (x y : X) :
    T.pairing x y ≤ dist T.vertex x * dist T.vertex y := by
  have he := sq_le_sq.mpr ((abs_dist_sub_le x y T.vertex).trans (le_abs_self _))
  rw [dist_comm x T.vertex,dist_comm y T.vertex] at he
  unfold ConeData.pairing ConeData.normSq
  linarith only [he]

theorem lower (x y : X) :
    -(dist T.vertex x * dist T.vertex y) ≤ T.pairing x y := by
  have he := (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ dist x T.vertex+dist T.vertex y)).mpr
    (dist_triangle x T.vertex y)
  rw [dist_comm x T.vertex] at he
  unfold ConeData.pairing ConeData.normSq
  linarith only [he]

def Horizontal (x : X) := ∃ y, ∀ z, T.pairing x z + T.pairing y z = 0

theorem zero : Horizontal T T.vertex :=
  ⟨T.vertex,fun _ => by simp⟩

variable {T} {x y z : X}

theorem opposites (e : ∀ z, T.pairing x z + T.pairing y z = 0) :
    T.Opposite x y := by
  have e1 := e x
  have e2 := e y
  rw [T.pairing_self,T.pairing_comm y x] at e1
  rw [T.pairing_self] at e2
  exact ⟨by linarith,by linarith⟩

theorem Horizontal.mul (hx : Horizontal T x) {r : ℝ} (hr : 0 ≤ r) :
    Horizontal T (T.scale r x) := by
  obtain ⟨y,hp⟩ := hx
  exact ⟨T.scale r y,fun z => by
    rw [T.pairing_scale_left hr,T.pairing_scale_left hr,←mul_add,hp,mul_zero]⟩

theorem Horizontal.dot (hx : Horizontal T x) (y z : X) :
    T.pairing (T.add h x y) z = T.pairing x z + T.pairing y z := by
  obtain ⟨u,hu⟩ := hx
  have he := T.pairing_translate h (opposites hu) (show T.Parallel x u z from hu z)
    (show T.Parallel x u y from hu y) zero_le_one
  rw [ConeData.translate, T.scale_one,one_mul] at he
  rw [T.pairing_comm, T.add_comm h x y,he,T.pairing_comm z y,add_comm]

theorem Horizontal.linear (hx : Horizontal T x) (y z : X) :
    T.pairing x (T.add h y z) = T.pairing x y + T.pairing x z := by
  obtain ⟨u,hu⟩ := hx
  have h1 := T.pairing_add h x y z
  have h2 := T.pairing_add h u y z
  linarith only [h1,h2,hu y,hu z,hu (T.add h y z)]

theorem Horizontal.add (hx : Horizontal T x) (hy : Horizontal T y) :
    Horizontal T (T.add h x y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have hh : Horizontal T a := ⟨x,fun z => by rw [add_comm,ha]⟩
  refine ⟨T.add h a b,fun z => ?_⟩
  rw [Horizontal.dot h (show Horizontal T x from ⟨a,ha⟩),hh.dot h]
  linarith only [ha z,hb z]

theorem Horizontal.iso (hx : Horizontal T x) : Isometry (T.add h x) := by
  apply Isometry.of_dist_eq
  intro y z
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [T.dist_sq (T.add h x y),T.dist_sq y z,T.normSq_add,T.normSq_add,hx.dot h,
    T.pairing_add_left, T.pairing_comm y (T.add h x z), hx.dot h, T.pairing_comm z y]
  ring

theorem Horizontal.inverse (e : ∀ z, T.pairing x z + T.pairing y z = 0) (z : X) :
    T.add h y (T.add h x z) = z := by
  have hy : Horizontal T y := ⟨x,fun z => by rw [add_comm,e]⟩
  apply Axis.ext T
  intro w
  rw [hy.dot h,Horizontal.dot h (show Horizontal T x from ⟨y,e⟩)]
  linarith only [e w]

end BOne.Axis
