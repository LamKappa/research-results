import Word3.GeomSlopes

/-!
A two-sided weighted chord projection with exact identity. The only price
assumption is availability of compatible diagonal prices on the tangent
cones, with the three logarithms costing at most one. Repeated endpoints and
collinear triples require no special argument.
-/
noncomputable section
namespace Word3.Geom
open OAI.HyperbolicObstruction Filter Topology Set
open scoped Classical

variable {X : Type*} [MetricSpace X] (h : CATZero X)

def Budget (x y z : X) : Prop :=
  ∀ o, ∃ P : Price (TangentCone h o),
    P.cost {TangentCone.log h o x, TangentCone.log h o y, TangentCone.log h o z} ≤ 1

theorem Budget.rotate {h : CATZero X} {x y z : X} (hb : Budget h x y z) : Budget h y z x := by
  intro o
  obtain ⟨P,hP⟩ := hb o
  refine ⟨P,?_⟩
  rw [show ({TangentCone.log h o y,TangentCone.log h o z,TangentCone.log h o x} :
      Finset (TangentCone h o)) = {TangentCone.log h o x,TangentCone.log h o y,
        TangentCone.log h o z} by ext; simp; tauto]
  exact hP

namespace Chord

private theorem balance {x y z : X} {t : ℝ} (ht : Regular h x y z t) :
    let p := h.segment x y t
    (1-t) * dist (TangentCone.log h p x) (TangentCone.log h p z) ^ 2 +
      t * dist (TangentCone.log h p y) (TangentCone.log h p z) ^ 2 =
      dist p z ^ 2 + t*(1-t)*dist x y ^ 2 := by
  intro p
  let T := TangentCone.coneData h p
  have h0 := ht.1.1
  have h1 := sub_pos.mpr ht.1.2
  have hn := Ioo_subset_Icc_self ht.1
  have hx : T.normSq (TangentCone.log h p x) = (t*dist x y)^2 := by
    rw [TangentCone.normSq_log, dist_comm, h.segment_left x y hn]
  have hy : T.normSq (TangentCone.log h p y) = ((1-t)*dist x y)^2 := by
    rw [TangentCone.normSq_log, h.segment_right x y hn]
  have hz : T.normSq (TangentCone.log h p z) = dist p z ^ 2 := TangentCone.normSq_log _ _ _
  have hp := parallel_at h ht
  unfold ConeData.Parallel axis at hp
  rw [ConeData.pairing_scale_left _ (inv_nonneg.mpr h1.le),
    ConeData.pairing_scale_left _ (inv_nonneg.mpr h0.le)] at hp
  have he : (1-t) * T.pairing (TangentCone.log h p x) (TangentCone.log h p z) +
      t * T.pairing (TangentCone.log h p y) (TangentCone.log h p z) = 0 := by
    field_simp at hp
    dsimp only [T,p]
    linarith only [hp]
  rw [T.dist_sq, T.dist_sq (TangentCone.log h p y), hx,hy,hz]
  linarith only [he]

theorem regular_project {x y z : X} (hb : Budget h x y z)
    {t : ℝ} (ht : Regular h x y z t) :
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ dist x z ∧ 0 ≤ q ∧ q ≤ dist y z ∧
      p + q + dist x y ≤ 2 ∧
      (1-t) * p ^ 2 + t * q ^ 2 = dist (h.segment x y t) z ^ 2 + t*(1-t)*dist x y ^ 2 := by
  let o := h.segment x y t
  obtain ⟨P,hP⟩ := hb o
  have h₀ := ht.1.1
  have h₁ := sub_pos.mpr ht.1.2
  have ht' := ConePlane.plane_price (TangentCone.coneData h o) (tangentCAT h o)
    P (opposite h x y ht.1) (parallel_at h ht) h₀ h₁
  rw [axis_undo h _ _ h₀, axis_undo h _ _ h₁, log_chord h x y ht.1,
    dist_comm (TangentCone.log h o z) (TangentCone.log h o x)] at ht'
  exact ⟨_,_,dist_nonneg,TangentCone.dist_log_le h o x z,dist_nonneg,
    TangentCone.dist_log_le h o y z,by dsimp only [o] at *; linarith only [hP,ht'],balance h ht⟩


theorem project {x y z : X} (hb : Budget h x y z)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ dist x z ∧ 0 ≤ q ∧ q ≤ dist y z ∧
      p + q + dist x y ≤ 2 ∧
      (1-t) * p ^ 2 + t * q ^ 2 = dist (h.segment x y t) z ^ 2 + t*(1-t)*dist x y ^ 2 := by
  obtain ⟨r,hr,hlim⟩ := mem_closure_iff_seq_limit.mp (regular_dense h x y z ht)
  choose p q hp hp' hq hq' hsum hid using fun n => regular_project h hb (hr n)
  let K := Icc (0:ℝ) (dist x z) ×ˢ Icc (0:ℝ) (dist y z)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hseq (n : ℕ) : (p n, q n) ∈ K := ⟨⟨hp n,hp' n⟩,hq n,hq' n⟩
  obtain ⟨⟨u,v⟩,huv,φ,hφ,hpair⟩ := hk.tendsto_subseq (x := fun n => (p n,q n)) hseq
  have hu : Tendsto (p ∘ φ) atTop (𝓝 u) := (continuous_fst.tendsto (u,v)).comp hpair
  have hv : Tendsto (q ∘ φ) atTop (𝓝 v) := (continuous_snd.tendsto (u,v)).comp hpair
  have hr' := hlim.comp hφ.tendsto_atTop
  have hc : Tendsto (fun n => h.segment x y (r (φ n))) atTop (𝓝 (h.segment x y t)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hh := (hr'.sub_const t).abs.mul_const (dist x y)
    rw [sub_self, abs_zero, zero_mul] at hh
    exact hh.congr' (Eventually.of_forall fun n =>
      (h.segment_dist x y (Ioo_subset_Icc_self (hr (φ n)).1) (Ioo_subset_Icc_self ht)).symm)
  refine ⟨u,v,huv.1.1,huv.1.2,huv.2.1,huv.2.2,?_,?_⟩
  · exact le_of_tendsto ((hu.add hv).add_const (dist x y))
      (Eventually.of_forall fun n => hsum (φ n))
  · have hl := (((hr'.const_sub 1).mul (hu.pow 2)).add (hr'.mul (hv.pow 2)))
    have hrhs := ((hc.dist (tendsto_const_nhds (x:=z))).pow 2).add
      ((hr'.mul (hr'.const_sub 1)).mul_const (dist x y ^ 2))
    exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall fun n => hid (φ n))) hrhs

end Chord
end Word3.Geom
