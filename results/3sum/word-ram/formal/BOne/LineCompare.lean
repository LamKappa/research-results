import BOne.LineMotion
import BOne.WidthExcess

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 800000
open scoped Classical Topology
namespace BOne.Line
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter

/-! A pair of insertion bounds controls the three-mark value. -/
open Finset
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X}
  (E : Basis T) {h : CATZero X} (A : Prices.Atlas K X) {S : Finset X}

include h in
theorem Basis.end_lower (disc : Disciplined A) (hs : T.vertex ∈ S) {t : ℝ} (ht : 0 < t) :
    Diagonal.cost A S+2*t ≤ E.ticket A S t + E.rev.ticket A S t := by
  rw [Basis.ticket,Basis.ticket,Basis.rev_vec,←Axis.opposite h A (E.neg _) disc hs]
  rw [add_comm]
  apply add_le_add_left
  rw [show 2*t=dist (E.vector t) (E.vector (-t)) by
    rw [E.segment,sub_neg_eq_add,abs_of_pos (by positivity)];ring]
  rw [←Diagonal.pair A]
  exact Diagonal.mono_cost _ (by simp [Finset.insert_subset_iff])

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {U : Finset Y}

theorem from_right {e : Y} (hs : T.vertex ∈ S) (hu : 0 ∈ U)
    (hom : Homogeneous T A) (disc : Disciplined A)
    (bound : ∀ t : ℝ, 0 ≤ t →
      J A T (E.trail h S t) E.up ≤ Width.shade (Width.past U t e) e)
    {v : ℝ} (hv : 0 < v) :
    E.ticket A S v - Diagonal.cost A S ≤ Width.ticket U e v - Width.price U := by
  have hc := ((E.continuous A disc S).sub (Width.ticket_cont U e)).continuousOn
    (s:=Set.Icc 0 v)
  have hb (t : ℝ) (ht : 0 ≤ t) := (E.right h A hom disc hs ht).sub (Width.right hu e ht)
  let φ := fun t => J A T (E.trail h S t) E.up - Width.shade (Width.past U t e) e
  have he := image_le_of_deriv_right_le_deriv_boundary (f':=φ)
    hc (fun t ht => (hb t ht.1).Ici_of_Ioi)
    (B:=fun _ => E.ticket A S 0 - Width.ticket U e 0)
    (B':=fun _ => 0) le_rfl continuousOn_const (fun _ _ => (hasDerivAt_const _ _).hasDerivWithinAt)
    (fun t ht => sub_nonpos.mpr (bound t ht.1)) (x:=v) ⟨hv.le,le_rfl⟩
  have r : E.ticket A S 0 = Diagonal.cost A S := by simp [Basis.ticket,E.zero,insert_eq_of_mem hs]
  have s : Width.ticket U e 0 = Width.price U := by simp [Width.ticket,insert_eq_of_mem hu]
  simp only [Pi.sub_apply,r,s] at he
  linarith only [he]

theorem bill {e : Y} (he : ‖e‖=1) (hs : T.vertex ∈ S) (hu : 0 ∈ U)
    (hom : Homogeneous T A) (disc : Disciplined A)
    (h1 : ∀ t : ℝ, 0 ≤ t →
      J A T (E.trail h S t) E.up ≤ Width.shade (Width.past U t e) e)
    (h2 : ∀ t : ℝ, 0 ≤ t →
      J A T (E.rev.trail h S t) E.rev.up ≤ Width.shade (Width.past U t (-e)) (-e)) :
    Width.price U ≤ Diagonal.cost A S := by
  by_contra! bad
  let b := Width.price U - Diagonal.cost A S
  let c := ∑ x ∈ U, ‖x‖^2
  have hb : 0 < b := sub_pos.mpr bad
  have hc : 0 ≤ c := sum_nonneg fun _ _ => sq_nonneg _
  let v := c/b+1
  have hv : 0 < v := by dsimp [v];positivity
  have hh := Width.end_bound hu he hv
  have hu' := E.end_lower (h:=h) A disc hs hv
  have hq : c/v < b := by
    rw [div_lt_iff₀ hv,show v=c/b+1 from rfl,mul_add,mul_div_cancel₀ _ hb.ne']
    linarith
  have lo := from_right E A hs hu hom disc h1 hv
  have hi := from_right E.rev A hs hu hom disc h2 hv
  unfold b c at hq
  linarith only [hq,hh,hu',lo,hi]

end BOne.Line
