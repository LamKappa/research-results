/-
Adapted from OpenAI, openai/math at d8a83e95f2784780115951f4e26343f0de305676.
Apache-2.0. Source directory lean/OAI/Geometry/HyperbolicGroups.
Basic.lean lines 84–98 and CATZero.lean through pairing_translates_opposite.
Imports narrowed and sections adjusted for Lean 4.35.0.
-/
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IsLUB
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

namespace OAI.HyperbolicObstruction
/-- A constant-speed metric segment, parametrized on [0,1]. -/
def IsSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y

def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y

/-- The CN characterization of CAT(0), with whole metric segments. -/
def CATZero (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y ∧
    ∀ z : X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist z (γ t) ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
        t * (1 - t) * dist x y ^ 2

end OAI.HyperbolicObstruction

namespace OAI

section
section
noncomputable section
open scoped Topology

noncomputable section
namespace HyperbolicObstruction
namespace CATZero

variable {X : Type*} [MetricSpace X]

/-- The comparison segment chosen from the CAT(0) comparison condition. -/
def segment (h : CATZero X) (x y : X) : ℝ → X := (h x y).choose

theorem segment_spec (h : CATZero X) (x y : X) :
    IsSegment (segment h x y) x y := (h x y).choose_spec.1

theorem segment_cn (h : CATZero X) (x y z : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist z (segment h x y t) ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (h x y).choose_spec.2 z t ht

theorem segment_left (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist x (segment h x y t) = t * dist x y := by
  have hs := (segment_spec h x y).2.2 0 (by norm_num) t ht
  rw [(segment_spec h x y).1] at hs
  simpa only [zero_sub, abs_neg, abs_of_nonneg ht.1] using hs

theorem segment_right (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h x y t) y = (1 - t) * dist x y := by
  have hs := (segment_spec h x y).2.2 t ht 1 (by norm_num)
  rw [(segment_spec h x y).2.1] at hs
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at hs
  simpa only [neg_sub] using hs

/-- CAT(0) comparison applies to any point with the prescribed division
    distances, rather than just to the initially chosen segment. -/
theorem eq_segment_of_dist (h : CATZero X) {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : dist x p = t * dist x y)
    (hy : dist p y = (1 - t) * dist x y) :
    p = segment h x y t := by
  have hc := segment_cn h x y p ht
  rw [dist_comm p x, hx, hy] at hc
  have hz : dist p (segment h x y t) ^ 2 ≤ 0 := by nlinarith [hc]
  have hn : 0 ≤ dist p (segment h x y t) := dist_nonneg
  exact dist_eq_zero.mp (by nlinarith)

theorem cn_of_dist (h : CATZero X) {x y p : X} (z : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : dist x p = t * dist x y)
    (hy : dist p y = (1 - t) * dist x y) :
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
      t * (1 - t) * dist x y ^ 2 := by
  rw [eq_segment_of_dist h ht hx hy]
  exact segment_cn h x y z ht

/-- Metric midpoint, available without completeness or properness. -/
def mid (h : CATZero X) (x y : X) : X := segment h x y (1 / 2)

theorem dist_left_mid (h : CATZero X) (x y : X) :
    dist x (mid h x y) = dist x y / 2 := by
  simpa [mid, div_eq_mul_inv, mul_comm] using segment_left h x y (t := 1 / 2) (by norm_num)

theorem dist_mid_right (h : CATZero X) (x y : X) :
    dist (mid h x y) y = dist x y / 2 := by
  have hs := segment_right h x y (t := 1 / 2) (by norm_num)
  norm_num at hs
  simpa [mid, div_eq_mul_inv, mul_comm] using hs

theorem mid_cn (h : CATZero X) (x y z : X) :
    dist z (mid h x y) ^ 2 ≤
      (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have hc := segment_cn h x y z (t := 1 / 2) (by norm_num)
  dsimp [mid]
  linarith [hc]

/-- Source Lemma `energy:quadrilateral`, with its midpoint error retained. -/
theorem quadrilateral (h : CATZero X) (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 + 4 * dist (mid h a c) (mid h b d) ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have hb := mid_cn h a c b
  have hd := mid_cn h a c d
  have hm := mid_cn h b d (mid h a c)
  rw [dist_comm b (mid h a c), dist_comm b a] at hb
  rw [dist_comm d (mid h a c), dist_comm d c] at hd
  linarith

end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction

/-- The metric description of nonnegative radial dilations in a Euclidean
cone, with the angular cosine eliminated by polarization. No linear or
associative addition is included. -/
structure ConeData (X : Type*) [MetricSpace X] where
  vertex : X
  scale : ℝ → X → X
  scale_zero : ∀ x, scale 0 x = vertex
  scale_one : ∀ x, scale 1 x = x
  radial_metric : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ∀ x y : X,
    dist (scale r x) (scale s y) ^ 2 =
      (r ^ 2 - r * s) * dist vertex x ^ 2 +
      (s ^ 2 - r * s) * dist vertex y ^ 2 + r * s * dist x y ^ 2

namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)

def normSq (x : X) : ℝ := dist T.vertex x ^ 2

def pairing (x y : X) : ℝ := (T.normSq x + T.normSq y - dist x y ^ 2) / 2

theorem normSq_nonneg (x : X) : 0 ≤ T.normSq x := sq_nonneg _

theorem pairing_comm (x y : X) : T.pairing x y = T.pairing y x := by
  simp only [pairing, dist_comm x y]
  ring

@[simp] theorem pairing_self (x : X) : T.pairing x x = T.normSq x := by
  simp [pairing]

@[simp] theorem normSq_vertex : T.normSq T.vertex = 0 := by simp [normSq]

@[simp] theorem pairing_vertex (x : X) : T.pairing T.vertex x = 0 := by
  simp [pairing, normSq]

theorem dist_sq (x y : X) :
    dist x y ^ 2 = T.normSq x + T.normSq y - 2 * T.pairing x y := by
  dsimp [pairing]
  ring

theorem normSq_scale {r : ℝ} (hr : 0 ≤ r) (x : X) :
    T.normSq (T.scale r x) = r ^ 2 * T.normSq x := by
  have hc := T.radial_metric r 0 hr (by norm_num) x x
  simpa [T.scale_zero, normSq, dist_comm] using hc

theorem pairing_scale {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x y : X) :
    T.pairing (T.scale r x) (T.scale s y) = r * s * T.pairing x y := by
  unfold pairing
  rw [T.normSq_scale hr, T.normSq_scale hs, T.radial_metric r s hr hs]
  dsimp [normSq]
  ring

theorem pairing_scale_left {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    T.pairing (T.scale r x) y = r * T.pairing x y := by
  simpa [T.scale_one] using T.pairing_scale hr (show (0 : ℝ) ≤ 1 by norm_num) x y

theorem pairing_scale_right {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    T.pairing x (T.scale r y) = r * T.pairing x y := by
  rw [T.pairing_comm, T.pairing_scale_left hr, T.pairing_comm y x]

/-- In a CAT(0) Euclidean cone, comparison towards the vertex is an equality.
The reverse bound is obtained by comparing towards twice the division point;
no flat-sector theorem is assumed. -/
theorem normSq_segment (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    T.normSq (CATZero.segment h x y t) =
      (1 - t) * T.normSq x + t * T.normSq y - t * (1 - t) * dist x y ^ 2 := by
  let p := CATZero.segment h x y t
  have hp : p = CATZero.segment h x y t := rfl
  have hleft := CATZero.segment_left h x y ht
  have hright := CATZero.segment_right h x y ht
  have lower := CATZero.segment_cn h x y T.vertex ht
  have upper := CATZero.segment_cn h x y (T.scale 2 p) ht
  have hpp := T.radial_metric 2 1 (by norm_num) (by norm_num) p p
  have hpx := T.radial_metric 2 1 (by norm_num) (by norm_num) p x
  have hpy := T.radial_metric 2 1 (by norm_num) (by norm_num) p y
  simp only [T.scale_one, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hpp
  simp only [T.scale_one] at hpx hpy
  rw [dist_comm p x, hp, hleft] at hpx
  rw [hp, hright] at hpy
  change T.normSq p ≤ _ at lower
  change dist (T.scale 2 p) p ^ 2 ≤ _ at upper
  rw [hpp, hpx, hpy] at upper
  dsimp only [normSq, p] at *
  nlinarith [lower, upper]


@[simp] theorem normSq_eq_zero (x : X) : T.normSq x = 0 ↔ x = T.vertex := by
  simp [normSq, dist_eq_zero, eq_comm]

@[simp] theorem scale_vertex {r : ℝ} (hr : 0 ≤ r) :
    T.scale r T.vertex = T.vertex := by
  apply (T.normSq_eq_zero _).mp
  rw [T.normSq_scale hr, T.normSq_vertex, mul_zero]

theorem scale_mul {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x : X) :
    T.scale r (T.scale s x) = T.scale (r * s) x := by
  have hd := T.dist_sq (T.scale r (T.scale s x)) (T.scale (r * s) x)
  rw [T.normSq_scale hr, T.normSq_scale hs, T.normSq_scale (mul_nonneg hr hs),
    T.pairing_scale hr (mul_nonneg hr hs), T.pairing_scale_left hs,
    T.pairing_self] at hd
  apply dist_eq_zero.mp
  nlinarith [sq_nonneg (dist (T.scale r (T.scale s x)) (T.scale (r * s) x))]

/-- Scalar-product concavity, derived directly from CN and radial equality. -/
theorem pairing_segment (h : CATZero X) (w x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * T.pairing w x + t * T.pairing w y ≤
      T.pairing w (CATZero.segment h x y t) := by
  have hc := CATZero.segment_cn h x y w ht
  unfold pairing
  rw [T.normSq_segment h x y ht]
  nlinarith [hc]

/-- The manuscript's two-vector cone addition (not an associative operation). -/
def add (h : CATZero X) (x y : X) : X := T.scale 2 (CATZero.mid h x y)

theorem normSq_mid (h : CATZero X) (x y : X) :
    T.normSq (CATZero.mid h x y) =
      (T.normSq x + T.normSq y) / 2 - dist x y ^ 2 / 4 := by
  have hm := T.normSq_segment h x y (t := 1 / 2) (by norm_num)
  change T.normSq (CATZero.mid h x y) = _ at hm
  linarith

theorem normSq_add (h : CATZero X) (x y : X) :
    T.normSq (T.add h x y) = T.normSq x + T.normSq y + 2 * T.pairing x y := by
  unfold add
  rw [T.normSq_scale (by norm_num), T.normSq_mid h, T.dist_sq x y]
  ring

theorem pairing_add_left (h : CATZero X) (x y : X) :
    T.pairing x (T.add h x y) = T.normSq x + T.pairing x y := by
  unfold add
  rw [T.pairing_scale_right (by norm_num)]
  unfold pairing
  rw [T.normSq_mid h, CATZero.dist_left_mid h]
  ring

theorem pairing_add_right (h : CATZero X) (x y : X) :
    T.pairing y (T.add h x y) = T.pairing x y + T.normSq y := by
  unfold add
  rw [T.pairing_scale_right (by norm_num)]
  unfold pairing
  rw [T.normSq_mid h, dist_comm y (CATZero.mid h x y), CATZero.dist_mid_right h]
  ring

/-- Source Equation `geom:sum-concavity`. -/
theorem pairing_add (h : CATZero X) (w x y : X) :
    T.pairing w x + T.pairing w y ≤ T.pairing w (T.add h x y) := by
  have hc := T.pairing_segment h w x y (t := 1 / 2) (by norm_num)
  change (1 - (1 / 2 : ℝ)) * T.pairing w x + (1 / 2 : ℝ) * T.pairing w y ≤
    T.pairing w (CATZero.mid h x y) at hc
  unfold add
  rw [T.pairing_scale_right (by norm_num)]
  linarith

/-- Normalized antipodal vectors sum to the cone vertex. -/
theorem add_antipodes (h : CATZero X) {c d : X}
    (hc : T.normSq c = 1) (hd : T.normSq d = 1)
    (hcd : T.pairing c d = -1) : T.add h c d = T.vertex := by
  apply (T.normSq_eq_zero _).mp
  rw [T.normSq_add h, hc, hd, hcd]
  norm_num

/-- The polar inequality of an isometrically embedded line. -/
theorem antipodal_pairing (h : CATZero X) {c d : X}
    (hc : T.normSq c = 1) (hd : T.normSq d = 1)
    (hcd : T.pairing c d = -1) (x : X) :
    T.pairing c x + T.pairing d x ≤ 0 := by
  have ha := T.pairing_add h x c d
  rw [T.add_antipodes h hc hd hcd, T.pairing_comm x T.vertex,
    T.pairing_vertex, T.pairing_comm x c, T.pairing_comm x d] at ha
  exact ha


@[simp] theorem add_vertex (h : CATZero X) (x : X) :
    T.add h x T.vertex = x := by
  have hn := T.normSq_add h x T.vertex
  have hp := T.pairing_add_left h x T.vertex
  rw [T.pairing_comm x T.vertex, T.pairing_vertex] at hn hp
  rw [T.normSq_vertex] at hn
  have hd := T.dist_sq x (T.add h x T.vertex)
  rw [hn, hp] at hd
  symm
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := T.add h x T.vertex)])

/-- Equal-length opposite points of a cone. The zero pair is permitted. -/
def Opposite (c d : X) : Prop :=
  T.normSq c = T.normSq d ∧ T.pairing c d = -T.normSq c

theorem Opposite.symm {c d : X} (hop : T.Opposite c d) : T.Opposite d c := by
  refine ⟨hop.1.symm, ?_⟩
  rw [T.pairing_comm, hop.2, hop.1]

theorem add_opposite (h : CATZero X) {c d : X} (hop : T.Opposite c d) :
    T.add h c d = T.vertex := by
  apply (T.normSq_eq_zero _).mp
  rw [T.normSq_add h, hop.2, ← hop.1]
  ring

theorem opposite_pairing (h : CATZero X) {c d : X} (hop : T.Opposite c d) (x : X) :
    T.pairing c x + T.pairing d x ≤ 0 := by
  have ha := T.pairing_add h x c d
  rw [T.add_opposite h hop, T.pairing_comm x T.vertex, T.pairing_vertex,
    T.pairing_comm x c, T.pairing_comm x d] at ha
  exact ha

/-- The zero set of the sum of the two Busemann coordinates of an axis.
All splitting identities used below are proved from CN, not assumed. -/
def Parallel (c d x : X) : Prop := T.pairing c x + T.pairing d x = 0

theorem Parallel.symm {c d x : X} (hx : T.Parallel c d x) : T.Parallel d c x := by
  unfold Parallel at *
  linarith

def translate (h : CATZero X) (c : X) (t : ℝ) (x : X) : X :=
  T.add h x (T.scale t c)

theorem normSq_translate (h : CATZero X) (c x : X) {t : ℝ} (ht : 0 ≤ t) :
    T.normSq (T.translate h c t x) =
      T.normSq x + t ^ 2 * T.normSq c + 2 * t * T.pairing c x := by
  unfold translate
  rw [T.normSq_add h, T.normSq_scale ht, T.pairing_scale_right ht,
    T.pairing_comm x c]
  ring

theorem pairing_translate_base (h : CATZero X) (c x : X) {t : ℝ} (ht : 0 ≤ t) :
    T.pairing x (T.translate h c t x) = T.normSq x + t * T.pairing c x := by
  unfold translate
  rw [T.pairing_add_left h, T.pairing_scale_right ht, T.pairing_comm x c]

theorem pairing_translate_axis (h : CATZero X) (c x : X) {t : ℝ} (ht : 0 ≤ t) :
    T.pairing c (T.translate h c t x) = T.pairing c x + t * T.normSq c := by
  rcases eq_or_lt_of_le ht with he | hpos
  · subst t
    simp [translate, T.scale_zero, T.add_vertex]
  · have hp := T.pairing_add_right h x (T.scale t c)
    rw [T.pairing_scale_left ht, T.pairing_scale_right ht, T.normSq_scale ht,
      T.pairing_comm x c] at hp
    change t * T.pairing c (T.translate h c t x) = _ at hp
    nlinarith

theorem pairing_translate_ge (h : CATZero X) (c x w : X) {t : ℝ} (ht : 0 ≤ t) :
    T.pairing w x + t * T.pairing w c ≤ T.pairing w (T.translate h c t x) := by
  have hp := T.pairing_add h w x (T.scale t c)
  rwa [T.pairing_scale_right ht] at hp

/-- Translating towards either end of an axis preserves its parallel set. -/
theorem parallel_translate (h : CATZero X) {c d x : X} (hop : T.Opposite c d)
    (hx : T.Parallel c d x) {t : ℝ} (ht : 0 ≤ t) :
    T.Parallel c d (T.translate h c t x) := by
  have hz := T.opposite_pairing h hop (T.translate h c t x)
  have hp := T.pairing_translate_ge h c x d ht
  rw [T.pairing_comm d c, hop.2] at hp
  unfold Parallel at hx ⊢
  rw [T.pairing_translate_axis h c x ht] at hz ⊢
  nlinarith

/-- The two cone translations are inverse on the parallel set. -/
theorem translate_inverse (h : CATZero X) {c d x : X} (hop : T.Opposite c d)
    (hx : T.Parallel c d x) {t : ℝ} (ht : 0 ≤ t) :
    T.translate h d t (T.translate h c t x) = x := by
  have hyp := T.parallel_translate h hop hx ht
  have hyc := T.pairing_translate_axis h c x ht
  have hy := T.normSq_translate h c x ht
  have hz := T.normSq_translate h d (T.translate h c t x) ht
  have hzx := T.pairing_translate_ge h d (T.translate h c t x) x ht
  rw [T.pairing_translate_base h c x ht, T.pairing_comm x d] at hzx
  have hd := T.dist_sq x (T.translate h d t (T.translate h c t x))
  unfold Parallel at hx hyp
  rw [← hop.1] at hz
  have hnorm : T.normSq (T.translate h d t (T.translate h c t x)) = T.normSq x := by
    nlinarith
  rw [hnorm] at hd
  symm
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := x) (y := T.translate h d t (T.translate h c t x))]

/-- Exact scalar-product translation formula on the parallel set. It is the
needed parallel-set splitting identity, proved without a product theorem. -/
theorem pairing_translate (h : CATZero X) {c d x y : X} (hop : T.Opposite c d)
    (hx : T.Parallel c d x) (hy : T.Parallel c d y) {t : ℝ} (ht : 0 ≤ t) :
    T.pairing x (T.translate h c t y) = T.pairing x y + t * T.pairing c x := by
  have hlo := T.pairing_translate_ge h c y x ht
  have hhi := T.pairing_translate_ge h d (T.translate h c t y) x ht
  rw [T.translate_inverse h hop hy ht, T.pairing_comm x d] at hhi
  rw [T.pairing_comm x c] at hlo
  unfold Parallel at hx
  nlinarith


theorem add_comm (h : CATZero X) (x y : X) : T.add h x y = T.add h y x := by
  have hm : CATZero.mid h y x = CATZero.mid h x y := by
    apply CATZero.eq_segment_of_dist h (t := 1 / 2) (by norm_num)
    · rw [dist_comm x (CATZero.mid h y x), CATZero.dist_mid_right h, dist_comm y x]
      ring
    · rw [dist_comm (CATZero.mid h y x) y, CATZero.dist_left_mid h, dist_comm y x]
      ring
  unfold add
  rw [hm]

theorem pairing_translates_same (h : CATZero X) {c d x y : X}
    (hop : T.Opposite c d) (hx : T.Parallel c d x) (hy : T.Parallel c d y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    T.pairing (T.translate h c s x) (T.translate h c t y) =
      T.pairing x y + s * T.pairing c y + t * T.pairing c x +
        s * t * T.normSq c := by
  rw [T.pairing_translate h hop (T.parallel_translate h hop hx hs) hy ht,
    T.pairing_comm (T.translate h c s x) y, T.pairing_translate h hop hy hx hs,
    T.pairing_translate_axis h c x hs, T.pairing_comm y x]
  ring

theorem pairing_translates_opposite (h : CATZero X) {c d x y : X}
    (hop : T.Opposite c d) (hx : T.Parallel c d x) (hy : T.Parallel c d y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    T.pairing (T.translate h c s x) (T.translate h d t y) =
      T.pairing x y + s * T.pairing c y - t * T.pairing c x -
        s * t * T.normSq c := by
  have hpx := T.parallel_translate h hop hx hs
  have hc := T.pairing_translate_axis h c x hs
  rw [T.pairing_translate h (hop.symm T) (hpx.symm T) (hy.symm T) ht,
    T.pairing_comm (T.translate h c s x) y, T.pairing_translate h hop hy hx hs,
    T.pairing_comm y x]
  unfold Parallel at hpx
  nlinarith

end ConeData
end HyperbolicObstruction
end
end
end
end
end
end OAI
