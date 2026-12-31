import BOne.AxisCellGain

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! The pivot may be an arbitrary point. After horizontal translation
the rooted ordinary gains apply also to an unchanged base list. -/
open Filtration Press
variable {X K I : Type} [MetricSpace X] [Field K] (T : ConeData X)
    (A : Prices.Atlas K X) [Fintype I] [DecidableEq I]

def joined (S : Finset X) (y : I → X) (a : I → ℝ) := S ∪ univ.image (feeSites T y a)

omit [DecidableEq I] in
theorem held (S : Finset X) (y : I → X) (a : I → ℝ) (h0 : T.vertex ∈ S) :
    marks T (feeSites T (Sum.elim (fun x : S => (x:X)) y)
      (Sum.elim (fun _ => 1) a)) = joined T S y a := by
  ext u
  rw [mem_marks,joined,mem_union,mem_image]
  constructor
  · rintro (rfl|⟨z,hz⟩)
    · exact .inl h0
    cases z with
    | inl x =>
      left
      rw [hz]
      simpa only [feeSites,Sum.elim_inl,inv_one,T.scale_one] using x.2
    | inr i => exact .inr ⟨i,mem_univ _,hz.symm⟩
  rintro (hu|⟨i,_,hi⟩)
  · right
    exact ⟨Sum.inl ⟨u,hu⟩,by simp [feeSites,T.scale_one]⟩
  exact .inr ⟨.inr i,hi.symm⟩

theorem gain_rate (y : I → X) (a : I → ℝ) (p : ℝ) (x : X) :
    profit T A x y a p =
      inc A (marks T (feeSites T y a)) (T.scale p⁻¹ x) := by
  rw [profit,Gain.value,full_eq,full_zero,inc,cost_marks]

theorem affine (g : Gains T A) (S : Finset X) (h0 : T.vertex ∈ S)
    (y : I → X) (x : X) {a b : I → ℝ} (ha : Press.Pos a) (hb : Press.Pos b)
    {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    min (inc A (joined T S y a) x) (inc A (joined T S y b) x) ≤
      inc A (joined T S y (blend a b v)) x := by
  rcases (dist_nonneg (x:=T.vertex) (y:=x)).eq_or_lt with he|hr
  · rw [←dist_eq_zero.mp he.symm]
    have h (u : I → ℝ) : inc A (joined T S y u) T.vertex = 0 := by
      simp [inc,insert_eq_of_mem (show T.vertex ∈ joined T S y u from mem_union_left _ h0)]
    rw [h,h,h,min_self]
  let r := dist T.vertex x
  have hx : dist T.vertex (T.scale r⁻¹ x) = 1 := by
    rw [length T (inv_nonneg.mpr hr.le),inv_mul_cancel₀ hr.ne']
  let up (a : I → ℝ) : (↥S ⊕ I) → ℝ := Sum.elim (fun _ => 1) a
  have hp (u : I → ℝ) (h : Press.Pos u) : Press.Pos (up u) := by
    rintro (j|j)
    · exact one_pos
    exact h j
  let f := Sum.elim (fun x : S => (x:X)) y
  have h := (g _ f hx _ _ (hp a ha) (hp b hb) r⁻¹ r⁻¹ v
    (inv_pos.mpr hr) (inv_pos.mpr hr) hv).1
  have eq : blend (up a) (up b) v = up (blend a b v) := by
    funext i
    rcases i with i|i
    · simp only [blend,up,Sum.elim_inl];ring
    rfl
  rw [eq,show Gain.mix r⁻¹ r⁻¹ v=r⁻¹ by unfold Gain.mix;ring] at h
  have E (c : I → ℝ) :
      profit T A (T.scale r⁻¹ x) f (up c) r⁻¹ = inc A (joined T S y c) x := by
    rw [gain_rate,inv_inv,T.scale_mul hr.le (inv_nonneg.mpr hr.le),mul_inv_cancel₀ hr.ne',
      T.scale_one]
    exact congrArg (fun Z => inc A Z x) (held T S y c h0)
  rwa [E,E,E] at h

end BOne.Axis
