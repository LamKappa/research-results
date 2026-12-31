import BOne.StarPrice

/-! Existence without local compactness. Minimize the maximum violation
of three squared radius constraints to close the upper distance set.
Only the three-dimensional radius box has to be compact. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 600000
namespace BOne.Median
open OAI.HyperbolicObstruction Set
variable {X : Type} [MetricSpace X]

def radii (v : Fin 3 → X) (x : X) (i : Fin 3) := dist x (v i)
def excess (d r : Fin 3 → ℝ) :=
  max (d 0 ^ 2 - r 0 ^ 2) (max (d 1 ^ 2 - r 1 ^ 2) (d 2 ^ 2 - r 2 ^ 2))

theorem excess_le {d r : Fin 3 → ℝ} {t : ℝ} :
    excess d r ≤ t ↔ ∀ i, d i ^ 2 - r i ^ 2 ≤ t := by
  simp only [excess,max_le_iff,Fin.forall_fin_succ]
  simp

theorem excess_cn (h : CATZero X) (v : Fin 3 → X) (r : Fin 3 → ℝ) (x y : X) :
    excess (radii v (h.mid x y)) r ≤
      (excess (radii v x) r + excess (radii v y) r) / 2 - dist x y ^ 2 / 4 := by
  rw [excess_le]
  intro i
  have hm := h.mid_cn x y (v i)
  rw [dist_comm _ (h.mid x y), dist_comm (v i) x,dist_comm (v i) y] at hm
  have hx := excess_le.mp (le_refl (excess (radii v x) r)) i
  have hy := excess_le.mp (le_refl (excess (radii v y) r)) i
  unfold radii at hx hy ⊢
  linarith only [hm,hx,hy]

theorem can_reach [CompleteSpace X] (h : CATZero X) (v : Fin 3 → X)
    (r : Fin 3 → ℝ) (hr : 0 ≤ r) (hc : r ∈ closure (range (radii v))) :
    ∃ x, radii v x ≤ r := by
  let _ : Nonempty X := ⟨v 0⟩
  let f := fun x => excess (radii v x) r
  have hf : Continuous f := by unfold f excess radii;fun_prop
  have hb : BddBelow (range f) := by
    refine ⟨-(r 0)^2,?_⟩
    rintro _ ⟨x,rfl⟩
    have hh := excess_le.mp (le_refl (f x)) 0
    linarith only [hh,sq_nonneg (radii v x 0)]
  obtain ⟨o,ho⟩ := strongly_convex_minimum h.mid f hf hb (excess_cn h v r)
  have le : f o ≤ excess r r := by
    refine closure_minimal (t:={d | f o ≤ excess d r}) ?_ ?_ hc
    · rintro _ ⟨x,rfl⟩
      exact ho x
    · apply isClosed_le continuous_const
      unfold excess
      fun_prop
  have hz : f o ≤ 0 := le.trans (excess_le.mpr (by simp))
  refine ⟨o,fun i => (sq_le_sq₀ dist_nonneg (hr i)).mp ?_⟩
  exact sub_nonpos.mp (excess_le.mp hz i)

def linear (a b : ℝ) (r : Fin 3 → ℝ) := a*r 0 + b*r 1 + b*r 2

theorem exists_min [CompleteSpace X] (h : CATZero X) (v : Fin 3 → X)
    {a b : ℝ} (hb : 0 < b) (hle : b ≤ a) :
    ∃ o, ∀ w, load a b v o ≤ load a b v w := by
  let w := linear a b
  let R := radii v (v 0)
  let U : Fin 3 → ℝ := fun _ => w R / b
  let E := Icc 0 U ∩ closure (range (radii v))
  have join (z : X) (hz : w (radii v z) ≤ w R) : radii v z ∈ E := by
    refine ⟨⟨fun _ => dist_nonneg,fun i => (le_div_iff₀ hb).mpr (le_trans ?_ hz)⟩,
      subset_closure (mem_range_self _)⟩
    have u : 0 ≤ radii v z 0 := dist_nonneg
    have l : 0 ≤ radii v z 1 := dist_nonneg
    have r : 0 ≤ radii v z 2 := dist_nonneg
    dsimp [w,linear]
    fin_cases i <;> dsimp <;> nlinarith only [mul_le_mul_of_nonneg_right hle u,
      mul_nonneg hb.le u,mul_nonneg hb.le l,mul_nonneg hb.le r]
  have hc : IsCompact E := isCompact_Icc.inter_right isClosed_closure
  have hcont : Continuous w := by unfold w linear;fun_prop
  obtain ⟨r,hr,low⟩ := hc.exists_isMinOn ⟨R,join (v 0) le_rfl⟩ hcont.continuousOn
  obtain ⟨o,ho⟩ := can_reach h v r hr.1.1 hr.2
  refine ⟨o,fun z => ?_⟩
  change w (radii v o) ≤ w (radii v z)
  have ha := hb.trans_le hle
  have ht : w (radii v o) ≤ w r :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ho 0) ha.le)
      (mul_le_mul_of_nonneg_left (ho 1) hb.le)) (mul_le_mul_of_nonneg_left (ho 2) hb.le)
  rcases le_total (w (radii v z)) (w R) with ht'|ht'
  · exact ht.trans (low (join z ht'))
  exact ht.trans ((low (join (v 0) le_rfl)).trans ht')

end BOne.Median
