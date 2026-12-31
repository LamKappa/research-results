import BOne.FilmOrdered
import OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi.Radial

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8400
set_option maxHeartbeats 620000
open scoped Classical Topology
namespace BOne.Press
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Energy Finset Filter Filtration

/-! Continuous convex pressure on strictly positive fees. The functional
is exactly Energy.variational and uses the normalization of Multi.Q.
The cost-continuity argument generalizes Profile/Root.lean in the
pinned OAI source to arbitrary finite alphabets. -/
variable {I : Type} [Fintype I]

def Pos (s : I → ℝ) := ∀ i, 0 < s i
theorem isOpen_pos : IsOpen {s : I → ℝ | Pos s} := by
  simp only [Pos, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

omit [Fintype I] in
theorem Pos.scale {s : I → ℝ} (hs : Pos s) {r : ℝ} (hr : 0 < r) : Pos (r • s) :=
  fun i => mul_pos hr (hs i)

theorem cost_cont (s : I → ℝ) : Continuous (cost s) := by unfold cost;fun_prop

theorem cost_mul (s x : I → ℝ) (t : ℝ) : cost s (t • x) = t*cost s x := by
  simp only [cost,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem cost_sub (s v x : I → ℝ) : cost (s-v) x = cost s x - cost v x := by
  simp only [cost,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem cost_add (s v x : I → ℝ) : cost (s+v) x = cost s x + cost v x := by
  simp only [cost,Pi.add_apply,add_mul,sum_add_distrib]

variable [Nonempty I] [DecidableEq I] {K : Type} [Field K] [Infinite K]
variable (f : Tensor K (Option I) →+* NNReal) {d : ℝ} {s : I → ℝ}

abbrev price (d : ℝ) := variational (Multi.widths f d) d

omit [DecidableEq I] [Infinite K] [Nonempty I] in
theorem price_le {b : ℝ} (h : ∀ x, Pos x → d + Multi.widths f d x - cost s x ≤ b) :
    price f d s ≤ b :=
  csSup_le ⟨_,⟨fun _ => 1,fun _ => one_pos,rfl⟩⟩ (by rintro _ ⟨x,hx,rfl⟩;exact h x hx)

variable (hf : Monotone f) (hd : 0 < d)
include hf hd
theorem bid (hs : Pos s) {x : I → ℝ} (hx : Pos x) :
    d + d*Real.log (profile f x) - cost s x ≤ price f d s :=
  Multi.widths_le hf hd hs hx

theorem price_convex : ConvexOn ℝ {s | Pos s} (price f d) := by
  constructor
  · intro x hx y hy a b ha hb hab i
    change 0 < a * x i + b * y i
    rcases ha.eq_or_lt with rfl | hp
    · simpa [show b=1 by linarith] using hy i
    exact add_pos_of_pos_of_nonneg (mul_pos hp (hx i)) (mul_nonneg hb (hy i).le)
  intro v hv w hw a b ha hb hab
  apply price_le
  intro x hx
  have he : cost (a • v + b • w) x = a*cost v x+b*cost w x := by
    simp only [cost, Pi.smul_apply, smul_eq_mul, Pi.add_apply, mul_sum, ←sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  have hh : (a+b)*(d+d*Real.log (profile f x))=d+d*Real.log (profile f x) := by
    rw [hab,one_mul]
  rw [he,smul_eq_mul,smul_eq_mul,Multi.widths]
  linarith only [mul_le_mul_of_nonneg_left (bid f hf hd hv hx) ha,
    mul_le_mul_of_nonneg_left (bid f hf hd hw hx) hb,hh]

theorem cont (hs : Pos s) : ContinuousAt (price f d) s :=
  ((price_convex f hf hd).continuousOn isOpen_pos).continuousAt (isOpen_pos.mem_nhds hs)

end BOne.Press
