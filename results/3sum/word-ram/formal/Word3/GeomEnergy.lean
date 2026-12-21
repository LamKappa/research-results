import Word3.GeomCone
import Mathlib.Tactic.LinearCombination

/-!
Three-point squared-distance minima and transfer to the completed tangent cone.
The transfer uses the triangle inequality at finite scale and completeness.
-/

noncomputable section
namespace Word3.Geom

open OAI.HyperbolicObstruction Filter Topology UniformSpace

variable {X : Type*} [MetricSpace X]

def energy (a b c : ℝ) (x y z w : X) : ℝ :=
  a * dist w x ^ 2 + b * dist w y ^ 2 + c * dist w z ^ 2

theorem energy_continuous (a b c : ℝ) (x y z : X) :
    Continuous (energy a b c x y z) := by
  unfold energy
  fun_prop

theorem energy_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (x y z w : X) : 0 ≤ energy a b c x y z w := by
  unfold energy
  positivity

theorem energy_cn (h : CATZero X) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : a + b + c = 1) (x y z p q : X) :
    energy a b c x y z (h.mid p q) ≤
    (energy a b c x y z p + energy a b c x y z q) / 2 - dist p q ^ 2 / 4 := by
  have f (u : X) := h.mid_cn p q u
  have hx := f x
  have hy := f y
  have hz := f z
  rw [dist_comm x, dist_comm x p, dist_comm x q] at hx
  rw [dist_comm y, dist_comm y p, dist_comm y q] at hy
  rw [dist_comm z, dist_comm z p, dist_comm z q] at hz
  unfold energy
  linear_combination a * hx + b * hy + c * hz - (dist p q ^ 2 / 4) * hs

theorem exists_center [CompleteSpace X] (h : CATZero X)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (x y z : X) :
    ∃ o : X, ∀ w, energy a b c x y z o + dist o w ^ 2 ≤ energy a b c x y z w := by
  let : Nonempty X := ⟨x⟩
  have hcn := energy_cn h ha hb hc hs x y z
  obtain ⟨o, ho⟩ := strongly_convex_minimum h.mid _ (energy_continuous a b c x y z)
    ⟨0, by rintro _ ⟨w,rfl⟩; exact energy_nonneg ha hb hc x y z w⟩ hcn
  exact ⟨o, strongly_convex_variance h.mid h.dist_left_mid _ hcn o ho⟩

theorem center_distance_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) {x y z o : X}
    (ho : ∀ w, energy a b c x y z o + dist o w ^ 2 ≤ energy a b c x y z w)
    (w : X) (hx : dist w x ≤ 1) (hy : dist w y ≤ 1) (hz : dist w z ≤ 1) :
    dist o w ≤ 1 := by
  have hf : energy a b c x y z w ≤ 1 := by
    unfold energy
    have h1 := (sq_le_sq₀ dist_nonneg zero_le_one).mpr hx
    have h2 := (sq_le_sq₀ dist_nonneg zero_le_one).mpr hy
    have h3 := (sq_le_sq₀ dist_nonneg zero_le_one).mpr hz
    linear_combination a * h1 + b * h2 + c * h3 + hs
  nlinarith only [ho w, hf, energy_nonneg ha hb hc x y z o, sq_nonneg (dist o w - 1)]

theorem tangentCAT (h : CATZero X) (o : X) : CATZero (TangentCone h o) :=
  catZero_of_midpoints (TangentCone.coneMid h o) (TangentCone.coneMid_left h o)
    (TangentCone.coneMid_cn h o)

private theorem shrink_comparison (h : CATZero X) (o x w : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * dist w x ^ 2 ≤ dist w (h.segment o x t) ^ 2 + t * (1-t) * dist o x ^ 2 := by
  have hk := dist_triangle w (h.segment o x t) x
  rw [h.segment_right o x ht] at hk
  have hb := (sq_le_sq₀ dist_nonneg (dist_nonneg.trans hk)).mpr hk
  have h0 : 0 ≤ (1-t) * (dist w (h.segment o x t) - t * dist o x) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)
  have ht0 := ht.1
  linear_combination t * hb + h0

private theorem shrink_energy (h : CATZero X) {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (x y z o : X)
    (ho : ∀ w, energy a b c x y z o ≤ energy a b c x y z w)
    (w : X) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    energy a b c x y z o ≤
      a * (dist w (h.segment o x t) / t) ^ 2 +
      b * (dist w (h.segment o y t) / t) ^ 2 +
      c * (dist w (h.segment o z t) / t) ^ 2 := by
  have htc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hm := ho w
  have hh : t ^ 2 * energy a b c x y z o ≤
      a * dist w (h.segment o x t) ^ 2 + b * dist w (h.segment o y t) ^ 2 +
      c * dist w (h.segment o z t) ^ 2 := by
    unfold energy at hm ⊢
    have ht0 := ht.1
    linear_combination t * hm + a * shrink_comparison h o x w htc +
      b * shrink_comparison h o y w htc + c * shrink_comparison h o z w htc
  rw [div_pow, div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc,
    ← mul_div_assoc, ← add_div, ← add_div, le_div_iff₀ (sq_pos_of_pos ht.1), mul_comm]
  exact hh

theorem tangent_minimum (h : CATZero X) {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (x y z o : X)
    (ho : ∀ w, energy a b c x y z o ≤ energy a b c x y z w) (w : TangentCone h o) :
    energy a b c x y z o ≤
    energy a b c (TangentCone.log h o x) (TangentCone.log h o y)
      (TangentCone.log h o z) w := by
  induction w using Completion.induction_on with
  | hp => exact isClosed_le continuous_const (energy_continuous _ _ _ _ _ _)
  | ih p =>
    have lim (x : X) : Tendsto (fun n => dist (TangentCone.atScale h o
          (TangentCone.shrink n) p) (h.segment o x (TangentCone.shrink n)) /
          TangentCone.shrink n) atTop
        (𝓝 (dist (p : TangentCone h o) (TangentCone.log h o x))) := by
      have hd := TangentCone.approxDist_tendsto h o p (TangentRay.log h o x)
      unfold TangentCone.approxDist at hd
      simpa only [TangentCone.log, Completion.dist_eq,
        TangentCone.atScale, TangentRay.log, NNReal.coe_one, mul_one] using hd
    exact ge_of_tendsto
      ((((lim x).pow 2).const_mul a |>.add (((lim y).pow 2).const_mul b)).add
        (((lim z).pow 2).const_mul c)) (Eventually.of_forall fun n =>
          shrink_energy h ha hb hc x y z o ho _ ⟨TangentCone.shrink_pos n, by
            unfold TangentCone.shrink
            exact one_div_le_one_div_of_le zero_lt_one (by simp) |>.trans (by norm_num)⟩)

theorem tangent_variance (h : CATZero X) {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1) (x y z o : X)
    (ho : ∀ w, energy a b c x y z o ≤ energy a b c x y z w) (w : TangentCone h o) :
    energy a b c x y z o + dist (TangentCone.vertex h o) w ^ 2 ≤
    energy a b c (TangentCone.log h o x) (TangentCone.log h o y)
      (TangentCone.log h o z) w := by
  let x' := TangentCone.log h o x
  let y' := TangentCone.log h o y
  let z' := TangentCone.log h o z
  let o' := TangentCone.vertex h o
  have he : energy a b c x' y' z' o' = energy a b c x y z o := by
    simp only [energy, x', y', z', o', TangentCone.dist_vertex_log]
  rw [← he]
  apply strongly_convex_variance (tangentCAT h o).mid (tangentCAT h o).dist_left_mid _
    (energy_cn (tangentCAT h o) ha hb hc hs x' y' z') o' _ w
  intro p
  rw [he]
  exact tangent_minimum h ha hb hc x y z o ho p

end Word3.Geom
