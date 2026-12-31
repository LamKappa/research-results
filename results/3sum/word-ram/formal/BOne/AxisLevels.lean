import BOne.AxisShiftGain

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! Shifts of individual old marks along a single horizontal direction.
The common list contains the negative axis and the negative bias. -/
open Filtration
variable {X K I : Type} [MetricSpace X] [Field K] [Fintype I] [DecidableEq I]
  {T : ConeData X} (h : CATZero X) (A : Prices.Atlas K X)
  {S : Finset X} {x y w n : X}

def move (T : ConeData X) (h : CATZero X) (S : Finset X) (n : X)
    (z : I → X) (a : I → ℝ) :=
  S ∪ univ.image (fun i => slide T h (z i) n (a i))

theorem rescale_shift (e : ∀ z, T.pairing w z+T.pairing n z=0) (z : X) {t : ℝ} (ht : 0 ≤ t) :
    T.scale (1+t)⁻¹ (slide T h z n t) =
      T.add h n (T.scale (1+t)⁻¹ (T.add h w z)) := by
  have hw : Horizontal T w := ⟨_,e⟩
  have hn : Horizontal T n := ⟨w,fun z => by rw [add_comm,e]⟩
  apply Axis.ext T
  intro u
  rw [T.pairing_scale_left (by positivity),slide,(hn.mul ht).dot h,T.pairing_scale_left ht,
    hn.dot h,T.pairing_scale_left (by positivity),hw.dot h,
    show T.pairing w u = - T.pairing n u by linarith only [e u]]
  field_simp
  ring

omit [DecidableEq I] in
theorem same_J (disc : Disciplined A) (hs : T.vertex ∈ S)
    (e : ∀ z, T.pairing w z + T.pairing n z=0)
    (z : I → X) {a : I → ℝ} (ha : 0 ≤ a) (x : X) :
    J A T (pull T h S n (T.add h w ∘ z) (fun i => 1+a i)) x =
      J A T (move T h S n z a) x := by
  have hp (i : I) : 0 < 1+a i := add_pos_of_pos_of_nonneg one_pos (ha i)
  have he (i : I) : T.scale (1+a i)⁻¹ (slide T h (z i) n (a i)) =
      (T.add h n ∘ feeSites T (T.add h w ∘ z) (fun i => 1+a i)) i :=
    rescale_shift h e (z i) (ha i)
  apply le_antisymm
  · refine j_aligned A T disc (mem_union_left _ hs) (mem_union_left _ hs) ?_ x
    intro u hu
    rcases mem_union.mp hu with hl|hr
    · exact ⟨1,one_pos,by rw [T.scale_one];exact mem_union_left _ hl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact ⟨_,inv_pos.mpr (hp i),mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,(he i).symm⟩)⟩
  refine j_aligned A T disc (mem_union_left _ hs) (mem_union_left _ hs) ?_ x
  intro u hu
  rcases mem_union.mp hu with hl|hr
  · exact ⟨1,one_pos,by rw [T.scale_one];exact mem_union_left _ hl⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  refine ⟨_,hp i,mem_union_right _ ?_⟩
  rw [←he,T.scale_mul (hp i).le (inv_nonneg.mpr (hp i).le),mul_inv_cancel₀ (hp i).ne',
    T.scale_one]
  exact mem_image_of_mem _ (mem_univ i)

theorem levels (hom : Homogeneous T A) (disc : Disciplined A) (g : Gains T A)
    (e : ∀ z, T.pairing w z+T.pairing n z=0)
    (ee : ∀ z, T.pairing x z+T.pairing y z=0)
    (hn : n ∈ S) (hy : y ∈ S) (hs : T.vertex ∈ S) (z : I → X) (u : X)
    {a b : I → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    min (charge_gain T A (move T h S n z a) x u) (charge_gain T A (move T h S n z b) x u) ≤
      charge_gain T A (move T h S n z (blend a b v)) x u := by
  let l := T.add h w ∘ z
  let lift := fun (c : I → ℝ) (i : I) => 1+c i
  have hq : 0 ≤ blend a b v := fun i => add_nonneg
    (mul_nonneg (sub_nonneg.mpr hv.2) (ha i)) (mul_nonneg hv.1 (hb i))
  have hp (c : I → ℝ) (hc : 0 ≤ c) : Press.Pos (lift c) :=
    fun i => add_pos_of_pos_of_nonneg one_pos (hc i)
  have he (c : I → ℝ) (hc : 0 ≤ c) :
      charge_gain T A (pull T h S n l (lift c)) x u = charge_gain T A (move T h S n z c) x u := by
    have hh := same_J h A disc (mem_insert_of_mem (b:=u) hs) e z hc x
    rw [charge_gain,charge_gain]
    rw [show J A T (pull T h S n l (lift c)) x = _ from same_J h A disc hs e z hc x]
    simp only [pull,move,insert_union,l,lift] at hh ⊢
    rw [hh]
  have h1 := shifted_gain h A hom disc g e ee hn hy hs l u (hp a ha) (hp b hb) hv
  have eq : blend (lift a) (lift b) v = lift (blend a b v) := by
    funext i
    unfold blend lift
    ring
  rwa [eq,he a ha,he b hb,he _ hq] at h1

end BOne.Axis
