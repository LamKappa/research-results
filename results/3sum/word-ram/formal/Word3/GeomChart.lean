import Word3.GeomFlat

/-!
Flat half-planes in a CAT(0) cone. The two axis vectors may have any
common length, including zero. The transverse vector may be parallel to
the axis. We use oblique coordinates to include all degeneracies.
-/

noncomputable section
namespace Word3.Geom
open OAI.HyperbolicObstruction
open scoped Classical

namespace ConePlane
variable {X : Type*} [MetricSpace X] (T : ConeData X) (h : CATZero X)

def eval (c d u : X) (x : Vec) : X :=
  if 0 ≤ x.1 then T.translate h c x.1 (T.scale x.2 u)
  else T.translate h d (-x.1) (T.scale x.2 u)

def form (c u : X) (x : Vec) : ℝ :=
  x.1 ^ 2 * T.normSq c + x.2 ^ 2 * T.normSq u + 2*x.1*x.2*T.pairing c u

variable {c d u : X}

theorem norm (hop : T.Opposite c d) (hu : T.Parallel c d u) {x : Vec} (hx : Up x) :
    T.normSq (eval T h c d u x) = form T c u x := by
  unfold eval form
  change 0 ≤ x.2 at hx
  split
  · rename_i hp
    rw [T.normSq_translate h _ _ hp, T.normSq_scale hx, T.pairing_scale_right hx]
    ring
  · rename_i hp
    have hn := neg_nonneg.mpr (not_le.mp hp).le
    have hd : T.pairing d u = -T.pairing c u := by unfold ConeData.Parallel at hu; linarith
    rw [T.normSq_translate h _ _ hn, T.normSq_scale hx, T.pairing_scale_right hx, ← hop.1, hd]
    ring

theorem pair (hop : T.Opposite c d) (hu : T.Parallel c d u) {x y : Vec}
    (hx : Up x) (hy : Up y) :
    T.pairing (eval T h c d u x) (eval T h c d u y) =
      x.1*y.1*T.normSq c + x.2*y.2*T.normSq u +
      (x.1*y.2+y.1*x.2)*T.pairing c u := by
  have hp (t : ℝ) (ht : 0 ≤ t) : T.Parallel c d (T.scale t u) := by
    unfold ConeData.Parallel
    rw [T.pairing_scale_right ht, T.pairing_scale_right ht, ← mul_add, hu, mul_zero]
  have hd : T.pairing d u = -T.pairing c u := by unfold ConeData.Parallel at hu; linarith
  change 0 ≤ x.2 at hx
  change 0 ≤ y.2 at hy
  have hpx := hp _ hx
  have hpy := hp _ hy
  unfold eval
  split <;> split
  · rename_i hs ht
    rw [T.pairing_translates_same h hop hpx hpy hs ht,
      T.pairing_scale hx hy, T.pairing_scale_right hy, T.pairing_scale_right hx, T.pairing_self]
    ring
  · rename_i hs ht
    rw [T.pairing_translates_opposite h hop hpx hpy hs (neg_nonneg.mpr (not_le.mp ht).le),
      T.pairing_scale hx hy, T.pairing_scale_right hy, T.pairing_scale_right hx, T.pairing_self]
    ring
  · rename_i hs ht
    rw [T.pairing_comm,
      T.pairing_translates_opposite h hop hpy hpx ht (neg_nonneg.mpr (not_le.mp hs).le),
      T.pairing_scale hy hx, T.pairing_scale_right hx, T.pairing_scale_right hy, T.pairing_self]
    ring
  · rename_i hs ht
    rw [T.pairing_translates_same h (hop.symm T) (hpx.symm T) (hpy.symm T)
      (neg_nonneg.mpr (not_le.mp hs).le) (neg_nonneg.mpr (not_le.mp ht).le),
      T.pairing_scale hx hy, T.pairing_scale_right hy, T.pairing_scale_right hx,
      T.pairing_self, ← hop.1, hd]
    ring

def chart (hop : T.Opposite c d) (hu : T.Parallel c d u) : Chart X where
  atPoint := eval T h c d u
  sq := form T c u
  homogeneous := by
    intro t x
    simp only [form, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  dist_sq := by
    intro x y hx hy
    rw [T.dist_sq, norm T h hop hu hx, norm T h hop hu hy, pair T h hop hu hx hy]
    simp only [form, Prod.fst_sub, Prod.snd_sub]
    ring

include h in
/-- Exact semiperimeter when the third ray is parallel to the axis.
No assertion of flatness for arbitrary triples is used. -/
theorem plane_price (P : Price X) (hop : T.Opposite c d) (hu : T.Parallel c d u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dist (T.scale a d) (T.scale b c) + dist (T.scale b c) u + dist u (T.scale a d) =
      2 * P.cost {T.scale a d,T.scale b c,u} := by
  let F := chart T h hop hu
  have hleft : F.atPoint (-a,0) = T.scale a d := by
    simp only [F,chart,eval, ite_eq_right (not_le.mpr (neg_neg_of_pos ha)), neg_neg,
      ConeData.translate, T.scale_zero]
    rw [T.add_comm, T.add_vertex]
  have hright : F.atPoint (b,0) = T.scale b c := by
    simp only [F,chart,eval, ite_eq_left hb.le, ConeData.translate, T.scale_zero]
    rw [T.add_comm, T.add_vertex]
  have htop : F.atPoint (0,1) = u := by
    simp only [F,chart,eval, le_refl, ite_true, ConeData.translate, T.scale_one, T.scale_zero,
      T.add_vertex]
  have he := F.triangle_price P (a := (-a,0)) (b := (b,0)) (c := (0,1))
    (by simp [Up]) (by simp [Up]) (by simp [Up]) (by simp [Up]) (by simp [Up]) (by simp [Up])
  rwa [hleft,hright,htop] at he

end ConePlane
end Word3.Geom
