import BOne.LineReturn
import BOne.MedianHull

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 800000
open scoped Classical Topology
namespace BOne.Line
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter

/-! A centered fan and a choice of nonstationary positive weights.
The displacement and all tested directions are explicit. -/
open Circle Geom TangentCone
variable {X K : Type} [MetricSpace X] [Field K]
  {T : ConeData X} {a b c : ℝ} {x y z : X}

theorem barycenter [CompleteSpace X] (h : CATZero X)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x y z : X) :
    ∃ p, ∀ w : X, energy a b c x y z p + (a+b+c)*dist p w^2 ≤ energy a b c x y z w := by
  let k := a+b+c
  have hp : 0 < k := by dsimp [k];positivity
  have he : a/k+b/k+c/k=1 := by rw [←add_div,←add_div];exact div_self hp.ne'
  obtain ⟨p,hp'⟩ := exists_center h (by positivity) (by positivity) (by positivity) he x y z
  have hq (u : X) : energy (a/k) (b/k) (c/k) x y z u = energy a b c x y z u / k := by
    unfold energy;ring
  refine ⟨p,fun w => ?_⟩
  have hv := hp' w
  rw [hq,hq] at hv
  field_simp at hv
  change energy _ _ _ _ _ _ _ + k * _ ≤ _
  linarith only [hv]

theorem displaced [CompleteSpace X] (h : CATZero X) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hw : ¬ Median.stationary T a b c x y z) :
    ∃ p, 0 < dist T.vertex p ∧ Median.stationary (coneData h p) a b c
      (log h p x) (log h p y) (log h p z) := by
  obtain ⟨p,hp⟩ := barycenter h ha hb hc x y z
  have hv : 0 < dist T.vertex p := by
    rcases (dist_nonneg (x:=T.vertex) (y:=p)).eq_or_lt with he|he
    · have hz : p=T.vertex := (dist_eq_zero.mp he.symm).symm
      subst p
      apply False.elim
      apply hw
      intro w
      have hh := hp w
      unfold energy at hh
      rw [dist_comm w x,dist_comm w y,dist_comm w z] at hh
      unfold ConeData.pairing ConeData.normSq
      linarith only [hh]
    exact he
  have hl (w : X) : energy a b c x y z p ≤ energy a b c x y z w :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (a+b+c)*dist p w^2)).trans (hp w)
  exact ⟨p,hv,Median.stationary_multiply h x y z p ha hb hc hl⟩

theorem base_center [CompleteSpace X] (h : CATZero X) (p : X)
    {U : Finset X} (A : Prices.Atlas K X) (disc : Disciplined A)
    (h1 : x ∈ U) (h2 : y ∈ U) (h3 : z ∈ U)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : ∀ u, energy a b c x y z p < energy a b c x y z u ∨ p=u) :
    Diagonal.cost A (insert p U) = Diagonal.cost A U := by
  obtain ⟨P,hP⟩ := disc
  obtain ⟨u,hu,hq⟩ := Median.free h P U ⟨x,h1⟩ p
  have le : energy a b c x y z u ≤ energy a b c x y z p :=
    add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hq x h1) 2) ha.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hq y h2) 2) hb.le))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hq z h3) 2) hc.le)
  have he := (hp u).resolve_left le.not_gt
  rw [hP,←he] at hu
  exact le_antisymm hu (Diagonal.mono_cost _ (Finset.subset_insert ..))

end BOne.Line
