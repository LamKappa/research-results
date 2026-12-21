import Word3.GeomProject

/-!
The weighted chord inequality and the three cyclic deficits. The first
tangent cone gives an exact radial variance identity. The second cones are
only used to bound the projected perimeter in Chord.project.
-/

noncomputable section
namespace Word3.Geom
open OAI.HyperbolicObstruction Set

/-- The two components are the distances to the first and second chord
endpoints. The last argument is the mass opposite that chord. -/
def ChordBound (d₀ d₁ d₂ D₀ D₁ c : ℝ) : Prop :=
  ∀ u v : ℝ, 0 < u → 0 < v →
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ d₁ ∧ 0 ≤ q ∧ q ≤ d₀ ∧ p+q+d₂ ≤ 2 ∧
      u * (d₁^2 - 2*D₀/c) + v * (d₀^2 - 2*D₁/c) ≤ u*p^2 + v*q^2

/-- The deficit at the first endpoint, written without polar coordinates.
The last argument is its squared radial distance. -/
def deficit (b c d₂ d₁ E r₀ : ℝ) : ℝ :=
  (b*d₂^2 + c*d₁^2 - E - r₀) / 2

theorem decompose {a b c : ℝ} (hs : a + b + c = 1) (d₀ d₁ d₂ E r₀ r₁ r₂ : ℝ)
    (he : a*r₀ + b*r₁ + c*r₂ = E) :
    E = a*b*d₂^2 + b*c*d₀^2 + c*a*d₁^2 -
      (a * deficit b c d₂ d₁ E r₀ + b * deficit c a d₀ d₂ E r₁ +
        c * deficit a b d₁ d₀ E r₂) := by
  unfold deficit
  linear_combination -(E / 2) * hs - (1/2:ℝ) * he

variable {X : Type*} [MetricSpace X]

def Variance (T : ConeData X) (a b c E : ℝ) (x y z : X) : Prop :=
  ∀ w : X, E + T.normSq w ≤ energy a b c x y z w

theorem Variance.rotate {T : ConeData X} {a b c E : ℝ} {x y z : X}
    (hv : Variance T a b c E x y z) : Variance T b c a E y z x := by
  intro w
  have hh := hv w
  unfold energy at hh ⊢
  linarith only [hh]

theorem Variance.nonneg {T : ConeData X} {a b c E : ℝ} {x y z : X}
    (hv : Variance T a b c E x y z) :
    0 ≤ deficit b c (dist x y) (dist z x) E (T.normSq x) := by
  have hh := hv x
  unfold energy at hh
  rw [dist_self,dist_comm x z] at hh
  unfold deficit
  linarith only [hh]

private theorem weighted {u v a b c t E d₀ d₁ d₂ r₀ r₁ p q g : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) (hs : a+b+c = 1)
    (ht : t = v/(u+v))
    (hproj : (1-t)*p^2 + t*q^2 = g + t*(1-t)*d₂^2)
    (hvar : E + ((1-t)*r₀ + t*r₁ - t*(1-t)*d₂^2) ≤
      a*(t*d₂)^2 + b*((1-t)*d₂)^2 + c*g) :
    u * (d₁^2 - 2*deficit b c d₂ d₁ E r₀/c) +
      v * (d₀^2 - 2*deficit c a d₀ d₂ E r₁/c) ≤ u*p^2 + v*q^2 := by
  have hh :
      (1-t)*(c*d₁^2 - 2*deficit b c d₂ d₁ E r₀) +
        t*(c*d₀^2 - 2*deficit c a d₀ d₂ E r₁) ≤ c*((1-t)*p^2 + t*q^2) := by
    unfold deficit
    linear_combination hvar - c*hproj - (t*(1-t)*d₂^2)*hs
  apply (mul_le_mul_iff_right₀ hc).mp
  have hsum := add_pos hu hv
  calc
    _ = (u+v)*((1-t)*(c*d₁^2 - 2*deficit b c d₂ d₁ E r₀) +
          t*(c*d₀^2 - 2*deficit c a d₀ d₂ E r₁)) := by
      rw [ht]
      field_simp
      ring
    _ ≤ (u+v)*(c*((1-t)*p^2 + t*q^2)) := mul_le_mul_of_nonneg_left hh hsum.le
    _ = _ := by
      rw [ht]
      field_simp
      ring

theorem Variance.chord {T : ConeData X} {a b c E : ℝ} {x y z : X}
    (hv : Variance T a b c E x y z) (hc : 0 < c) (hs : a+b+c=1)
    (h : CATZero X) (hb : Budget h x y z) :
    ChordBound (dist y z) (dist z x) (dist x y)
      (deficit b c (dist x y) (dist z x) E (T.normSq x))
      (deficit c a (dist y z) (dist x y) E (T.normSq y)) c := by
  intro u v hu hv'
  let t := v/(u+v)
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨div_pos hv' (add_pos hu hv'),
    (div_lt_one (add_pos hu hv')).mpr (by linarith only [hu])⟩
  obtain ⟨p,q,hp,hp',hq,hq',hper,hproj⟩ := Chord.project h hb ht
  rw [dist_comm x z] at hp'
  have hvar := hv (h.segment x y t)
  have ht' := Ioo_subset_Icc_self ht
  unfold energy at hvar
  rw [T.normSq_segment h x y ht', dist_comm _ x, h.segment_left x y ht',
      h.segment_right x y ht'] at hvar
  exact ⟨p,q,hp,hp',hq,hq',hper,weighted hu hv' hc hs rfl hproj hvar⟩


/-- Atomic interface for the scalar variance calculation. Each dᵢ is the
distance opposite i. The three ChordBound fields use cyclic order. -/
def GeometryData (a b c r₀ r₁ r₂ s₀ s₁ s₂ : ℝ) : Prop :=
  ∃ d₀ d₁ d₂ D₀ D₁ D₂ : ℝ,
    0 ≤ d₀ ∧ d₀ ≤ s₀ ∧ 0 ≤ d₁ ∧ d₁ ≤ s₁ ∧ 0 ≤ d₂ ∧ d₂ ≤ s₂ ∧
    0 ≤ D₀ ∧ 0 ≤ D₁ ∧ 0 ≤ D₂ ∧
    a*r₀^2 + b*r₁^2 + c*r₂^2 =
      a*b*d₂^2 + b*c*d₀^2 + c*a*d₁^2 - (a*D₀+b*D₁+c*D₂) ∧
    ChordBound d₀ d₁ d₂ D₀ D₁ c ∧
    ChordBound d₁ d₂ d₀ D₁ D₂ a ∧
    ChordBound d₂ d₀ d₁ D₂ D₀ b

def DoubleBudget (h : CATZero X) (x y z : X) : Prop :=
  ∀ o, Budget (tangentCAT h o)
    (TangentCone.log h o x) (TangentCone.log h o y) (TangentCone.log h o z)

theorem geometry_data [CompleteSpace X] (h : CATZero X) (x y z : X)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a+b+c=1)
    (hcost : DoubleBudget h x y z)
    (h₀ : dist y z ≤ 1) (h₁ : dist z x ≤ 1) (h₂ : dist x y ≤ 1) :
    ∃ o : X, dist o x ≤ 1 ∧ dist o y ≤ 1 ∧ dist o z ≤ 1 ∧
      GeometryData a b c (dist o x) (dist o y) (dist o z) (dist y z) (dist z x) (dist x y) := by
  obtain ⟨o,ho⟩ := exists_center h ha.le hb.le hc.le hs x y z
  have hm (w : X) : energy a b c x y z o ≤ energy a b c x y z w :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (ho w)
  have hd := center_distance_bound ha.le hb.le hc.le hs ho
  refine ⟨o,hd x (by simp) h₂ (by rwa [dist_comm]),
    hd y (by rwa [dist_comm]) (by simp) h₀,
    hd z h₁ (by rwa [dist_comm]) (by simp),?_⟩
  let T := TangentCone.coneData h o
  let X' := TangentCone.log h o x
  let Y' := TangentCone.log h o y
  let Z' := TangentCone.log h o z
  let E := energy a b c x y z o
  have hv : Variance T a b c E X' Y' Z' := tangent_variance h ha.le hb.le hc.le hs x y z o hm
  have hsum : a*T.normSq X' + b*T.normSq Y' + c*T.normSq Z' = E := by
    simp only [X',Y',Z',T,TangentCone.normSq_log,E,energy]
  refine ⟨_,_,_,_,_,_,dist_nonneg,TangentCone.dist_log_le h o y z,
    dist_nonneg,TangentCone.dist_log_le h o z x,dist_nonneg,TangentCone.dist_log_le h o x y,
    hv.nonneg,hv.rotate.nonneg,hv.rotate.rotate.nonneg,
    decompose hs _ _ _ _ _ _ _ hsum, hv.chord hc hs _ (hcost o),
    hv.rotate.chord ha (by linarith only [hs]) _ (hcost o).rotate,
    hv.rotate.rotate.chord hb (by linarith only [hs]) _ (hcost o).rotate.rotate⟩

end Word3.Geom
