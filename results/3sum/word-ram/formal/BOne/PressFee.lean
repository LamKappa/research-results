import BOne.PressHolder

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8400
set_option maxHeartbeats 620000
open scoped Classical Topology
namespace BOne.Press
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Energy Finset Filter Filtration

/-! At an ordered pair of maximizers, a single perspective inequality
gives the finite difference version of the pivot fee bound. -/
variable {I K : Type} [Fintype I] [Field K]
  {s t x y : I → ℝ} (p : I) {d a w r u : ℝ}

def Same (p : I) (s t : I → ℝ) := ∀ i, i ≠ p → s i=t i

theorem mix_cost (h : Same p s t) (hxy : x p=y p) (u : ℝ) :
    cost (blend s t u) (blend x y u) = mid u (cost s x) (cost t y) := by
  unfold cost mid
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold blend
  by_cases hp : i=p
  · rw [hp,hxy];ring
  rw [h i hp]
  ring

omit [Fintype I] in
theorem unit_width (h : 0 < x p) : ((x p)⁻¹ • x) p = 1 := inv_mul_cancel₀ h.ne'

omit [Fintype I] in
theorem ratio_order (h1 : 0 < x p) (h2 : 0 < y p) (hn : 0 ≤ x)
    (hp : y p ≤ x p) (ho : ∀ i, i ≠ p → x i ≤ y i) :
    (x p)⁻¹ • x ≤ (y p)⁻¹ • y := by
  intro i
  by_cases hi : i=p
  · rw [hi,unit_width p h1,unit_width p h2]
  exact mul_le_mul (inv_anti₀ h2 hp) (ho i hi) (hn i) (by positivity)

variable [DecidableEq I] [Nonempty I] [Infinite K]
  {f : Tensor K (Option I) →+* NNReal} (hf : Monotone f) (hd : 0 < d)
  (ha : 0 < a) (hb : a < 1) (he : Share p f a)
include hf hd ha hb he

theorem interpolate (hs : Pos s) (ht : Pos t)
    (hx : Optimal f d s x w) (hy : Optimal f d t y r) (hfee : Same p s t)
    (hpay : y p ≤ x p) (ho : ∀ i, i ≠ p → x i ≤ y i)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    expCost d a (price f d (blend s t u)) ≤
      mid u (expCost d a (price f d s)) (expCost d a (price f d t)) := by
  have px := hx.toBelow.pivot p hf ha he hb
  have py := hy.toBelow.pivot p hf ha he hb
  let A := (x p)⁻¹ • x
  let B := (y p)⁻¹ • y
  let X := ((x p)⁻¹*w)^a⁻¹
  let Y := ((y p)⁻¹*r)^a⁻¹
  let P := mid u (x p)⁻¹ (y p)⁻¹
  have hX : 0 < X := Real.rpow_pos_of_pos (mul_pos (inv_pos.mpr px) hx.pos) _
  have hY : 0 < Y := Real.rpow_pos_of_pos (mul_pos (inv_pos.mpr py) hy.pos) _
  have hp : 0 < P := mid_pos hu (inv_pos.mpr px) (inv_pos.mpr py)
  have same : A p=B p := (unit_width p px).trans (unit_width p py).symm
  have order : A ≤ B := ratio_order p px py hx.nonneg hpay ho
  have hw : Below f (blend A B u) ((mid u X Y)^a) :=
    Below.combine p hf ha he (hx.toBelow.mul hf (inv_pos.mpr px))
      (hy.toBelow.mul hf (inv_pos.mpr py)) same order hu
  have hc : cost (blend s t u) (P⁻¹ • blend A B u) = d := by
    rw [cost_mul,mix_cost p hfee same]
    have hA : cost s A = (x p)⁻¹*d := by unfold A;rw [cost_mul,hx.norm]
    have hB : cost t B = (y p)⁻¹*d := by unfold B;rw [cost_mul,hy.norm]
    rw [hA,hB,show mid u ((x p)⁻¹*d) ((y p)⁻¹*d) = P*d by unfold P mid;ring,
      inv_mul_cancel_left₀ hp.ne']
  have lower := (hw.mul hf (inv_pos.mpr hp)).normalized hf hd (blend_pos hs ht hu) hc
  have hv : 0 < expCost d a (price f d s) := Real.exp_pos _
  have hv' : 0 < expCost d a (price f d t) := Real.exp_pos _
  refine expCost_bound ha hb hd (mid_pos hu hX hY) hp (mid_pos hu hv hv') lower ?_
  have r1 : (x p)⁻¹ = X^a*(expCost d a (price f d s))^(1-a) := by
    rw [hx.eq];exact expCost_exact ha hb hd px hx.pos
  have r2 : (y p)⁻¹ = Y^a*(expCost d a (price f d t))^(1-a) := by
    rw [hy.eq];exact expCost_exact ha hb hd py hy.pos
  exact (congrArg₂ (mid u) r1 r2).le.trans (dual_geometric ha hb hX hY hv hv' hu)

end BOne.Press
