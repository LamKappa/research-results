import Word3.GeomChart
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Sequences

/-!
A derivative-free chord argument. At each interior point, the two normalized
endpoint pairing values bound a gap. Radial comparison on any subinterval
orders these gaps. Their non-empty interiors are countable and their places
have dense complement.
-/

noncomputable section
namespace Word3.Geom.Chord
open OAI.HyperbolicObstruction Topology Set Filter

private theorem dense_eq {L R : ℝ → ℝ}
    (h : ∀ t ∈ Ioo (0:ℝ) 1, L t ≤ R t)
    (hord : ∀ t ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) 1, t < s → R t ≤ L s)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    t ∈ closure {s | s ∈ Ioo (0:ℝ) 1 ∧ L s = R s} := by
  let B := {s | s ∈ Ioo (0:ℝ) 1 ∧ L s < R s}
  have hd : B.PairwiseDisjoint (fun s => Ioo (L s) (R s)) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases lt_or_gt_of_ne hxy with hxy|hyx
    · exact (hord x hx.1 y hy.1 hxy).not_gt (lt_trans hz'.1 hz.2)
    · exact (hord y hy.1 x hx.1 hyx).not_gt (lt_trans hz.1 hz'.2)
  have hcount := hd.countable_of_isOpen (fun _ _ => isOpen_Ioo)
    (fun _ hs => nonempty_Ioo.mpr hs.2)
  have hdense := dense_biInter_of_isOpen (f := fun s : ℝ => ({s} : Set ℝ)ᶜ)
    (fun _ _ => isOpen_compl_singleton) hcount (fun s _ => dense_compl_singleton s)
  apply mem_closure_iff.mpr
  intro U hu hut
  obtain ⟨s,⟨hs,hsi⟩,hs'⟩ := mem_closure_iff.mp (hdense t)
    (U ∩ Ioo 0 1) (hu.inter isOpen_Ioo) ⟨hut,ht⟩
  refine ⟨s,hs,hsi, (h s hsi).eq_of_not_lt ?_⟩
  intro hi
  exact (Set.mem_iInter₂.mp hs' s ⟨hsi,hi⟩) (Set.mem_singleton s)

variable {X : Type*} [MetricSpace X] (h : CATZero X)

def axis (p y : X) (t : ℝ) : TangentCone h p :=
  (TangentCone.coneData h p).scale t⁻¹ (TangentCone.log h p y)

theorem axis_undo (p y : X) {t : ℝ} (ht : 0 < t) :
    (TangentCone.coneData h p).scale t (axis h p y t) = TangentCone.log h p y := by
  unfold axis
  rw [ConeData.scale_mul _ ht.le (inv_nonneg.mpr ht.le), mul_inv_cancel₀ ht.ne',
    ConeData.scale_one]

def slope (p y z : X) (t : ℝ) : ℝ :=
  (TangentCone.coneData h p).pairing (axis h p y t) (TangentCone.log h p z)

private theorem towards (p q y z : X) {t r d : ℝ}
    (hr : 0 < r) (hrt : r ≤ t)
    (hpy : dist p y = t*d) (hpq : dist p q = r*d) (hqy : dist q y = (t-r)*d) :
    dist p z ^ 2 - dist q z ^ 2 ≤ 2 * r * slope h p y z t := by
  have ht := hr.trans_le hrt
  have ha : r/t ∈ Ioc (0:ℝ) 1 := ⟨div_pos hr ht, (div_le_one ht).mpr hrt⟩
  have he : q = h.segment p y (r/t) := by
    apply h.eq_segment_of_dist ⟨ha.1.le, ha.2⟩
    · rw [hpy,hpq]
      field_simp
    · rw [hpy,hqy]
      field_simp
  have hh := h.radialPairing_le_tangentPairing p y z ha (b:=1) (by norm_num)
  unfold CATZero.radialPairing at hh
  rw [← he, (h.segment_spec p z).2.1, one_pow, one_mul, mul_one,
    div_le_iff₀ (mul_pos (by norm_num) ha.1)] at hh
  unfold slope axis
  rw [ConeData.pairing_scale_left _ (inv_nonneg.mpr ht.le), TangentCone.pairing_log]
  calc
    _ ≤ h.tangentPairing p y z * (2 * (r/t)) := by
      linarith only [hh, mul_nonneg (sq_nonneg (r/t)) (sq_nonneg (dist p y))]
    _ = _ := by ring

def left (x y z : X) (t : ℝ) := slope h (h.segment x y t) x z t
def right (x y z : X) (t : ℝ) := -slope h (h.segment x y t) y z (1-t)

theorem slope_order (x y z : X) {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) (hts : t < s) : right h x y z t ≤ left h x y z s := by
  have ht' := Ioo_subset_Icc_self ht
  have hs' := Ioo_subset_Icc_self hs
  have hpq : dist (h.segment x y t) (h.segment x y s) = (s-t)*dist x y := by
    rw [h.segment_dist x y ht' hs', abs_of_nonpos (sub_nonpos.mpr hts.le), neg_sub]
  have h1 := towards h _ _ y z (sub_pos.mpr hts) (by linarith [hs.2] : s-t ≤ 1-t)
    (h.segment_right x y ht') hpq (by rw [h.segment_right x y hs']; ring)
  have h2 := towards h _ _ x z (sub_pos.mpr hts) (by linarith [ht.1] : s-t ≤ s)
    (by rw [dist_comm, h.segment_left x y hs']) (by rw [dist_comm, hpq])
    (by rw [dist_comm, h.segment_left x y ht']; ring)
  unfold left right
  apply (mul_le_mul_iff_right₀ (show 0 < 2*(s-t) from mul_pos (by norm_num) (sub_pos.mpr hts))).mp
  linarith only [h1,h2]


private theorem antipodal (p x y : X) (hh : dist p x + dist p y = dist x y) :
    h.tangentPairing p x y = -(dist p x * dist p y) := by
  apply le_antisymm _ (h.tangentPairing_lower p x y)
  apply csSup_le (h.tangentPairing_set_nonempty p x y)
  rintro _ ⟨a,ha,b,hb,rfl⟩
  have ht := dist_triangle4 x (h.segment p x a) (h.segment p y b) y
  rw [dist_comm x (h.segment p x a), h.segment_right p x ⟨ha.1.le, ha.2⟩,
    h.segment_right p y ⟨hb.1.le, hb.2⟩] at ht
  have hd : a * dist p x + b * dist p y ≤ dist (h.segment p x a) (h.segment p y b) := by
    linarith only [ht,hh]
  have hn := add_nonneg (mul_nonneg ha.1.le (dist_nonneg (x:=p) (y:=x)))
    (mul_nonneg hb.1.le (dist_nonneg (x:=p) (y:=y)))
  unfold CATZero.radialPairing
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) ha.1) hb.1)).mpr
  linarith only [(sq_le_sq₀ hn dist_nonneg).mpr hd]

private theorem pole_dist (x y : X) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    dist (h.segment x y t) x + dist (h.segment x y t) y = dist x y := by
  rw [dist_comm _ x, h.segment_left x y (Ioo_subset_Icc_self ht),
    h.segment_right x y (Ioo_subset_Icc_self ht)]
  ring

theorem log_chord (x y : X) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    dist (TangentCone.log h (h.segment x y t) x)
      (TangentCone.log h (h.segment x y t) y) = dist x y := by
  let p := h.segment x y t
  have hh := pole_dist h x y ht
  have hsq := (TangentCone.coneData h p).dist_sq (TangentCone.log h p x) (TangentCone.log h p y)
  rw [TangentCone.normSq_log, TangentCone.normSq_log, TangentCone.pairing_log,
    antipodal h p x y hh] at hsq
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [hsq, ← hh]
  dsimp [p]
  ring

private theorem axis_sq (p x : X) {s L : ℝ} (hs : 0 < s) (hh : dist p x = s*L) :
    (TangentCone.coneData h p).normSq (axis h p x s) = L ^ 2 := by
  unfold axis
  rw [ConeData.normSq_scale _ (inv_nonneg.mpr hs.le), TangentCone.normSq_log, hh]
  field_simp

theorem opposite (x y : X) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (TangentCone.coneData h (h.segment x y t)).Opposite
      (axis h (h.segment x y t) y (1-t)) (axis h (h.segment x y t) x t) := by
  have ht' := Ioo_subset_Icc_self ht
  have h1 := sub_pos.mpr ht.2
  have h0 := ht.1
  have hx : dist (h.segment x y t) x = t * dist x y := by
    rw [dist_comm, h.segment_left x y ht']
  have hy := h.segment_right x y ht'
  have he : dist (h.segment x y t) y + dist (h.segment x y t) x = dist y x := by
    rw [dist_comm y x, add_comm, pole_dist h x y ht]
  unfold ConeData.Opposite
  rw [axis_sq h _ _ h1 hy, axis_sq h _ _ h0 hx]
  refine ⟨rfl,?_⟩
  unfold axis
  rw [ConeData.pairing_scale _ (inv_nonneg.mpr h1.le) (inv_nonneg.mpr h0.le),
    TangentCone.pairing_log, antipodal h _ y x he, hx, hy]
  field_simp

def Regular (x y z : X) (t : ℝ) : Prop :=
  t ∈ Ioo (0:ℝ) 1 ∧ left h x y z t = right h x y z t

theorem regular_dense (x y z : X) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    t ∈ closure {s | Regular h x y z s} := by
  apply dense_eq (L:=left h x y z) (R:=right h x y z) _ (fun _ hs _ hu =>
    slope_order h x y z hs hu) ht
  intro s hs
  have hh := (TangentCone.coneData h (h.segment x y s)).opposite_pairing
    (tangentCAT h _) (opposite h x y hs) (TangentCone.log h _ z)
  unfold left right slope
  linarith only [hh]

theorem parallel_at {x y z : X} {t : ℝ} (ht : Regular h x y z t) :
    (TangentCone.coneData h (h.segment x y t)).Parallel
      (axis h (h.segment x y t) y (1-t)) (axis h (h.segment x y t) x t)
      (TangentCone.log h (h.segment x y t) z) := by
  have hh := ht.2
  unfold left right slope at hh
  unfold ConeData.Parallel
  rw [hh, add_neg_cancel]

end Word3.Geom.Chord
