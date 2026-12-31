import BOne.GaussSample
import BOne.GaussBias

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! A finite family of homogeneous signs separates every pair of
directions on which a prescribed finite group of scores oscillates. -/
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def level (i w : E) := score i w / √(dim E)
def oscillation (i j k : E) (p : E × E) :=
  max (dist p.1 p.2) (max |level i p.1-level i p.2|
    (max |level j p.1-level j p.2| |level k p.1-level k p.2|))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem separate {x y : E} (hx : ‖x‖=1) (hy : ‖y‖=1) (hne : x ≠ y) :
    0 < ⟪x,x-y⟫ ∧ ⟪y,x-y⟫ < 0 := by
  have h := pow_pos (norm_sub_pos_iff.mpr hne) 2
  rw [norm_sub_sq_real,hx,hy] at h
  rw [inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm x y,hx,hy]
  constructor <;> linarith

omit [MeasurableSpace E] [BorelSpace E] in
theorem finite_grid (i j k : E) {η : ℝ} (hη : 0 < η) :
    ∃ R : Finset E, ∀ x y : E, ‖x‖=1 → ‖y‖=1 →
      (∀ n ∈ R, 0 < ⟪x,n⟫ → 0 ≤ ⟪y,n⟫) → oscillation i j k (x,y) < η := by
  let S := Metric.sphere (0:E) 1
  let U := fun n : E => {p : E × E | 0 < ⟪p.1,n⟫ ∧ ⟪p.2,n⟫ < 0}
  have ho (n : E) : IsOpen (U n) :=
    (isOpen_lt (continuous_const (y:=(0:ℝ)))
      (show Continuous (fun p : E × E => ⟪p.1,n⟫) by fun_prop)).inter
      (isOpen_lt (show Continuous (fun p : E × E => ⟪p.2,n⟫) by fun_prop) continuous_const)
  have hc : Continuous (oscillation i j k) := by unfold oscillation level;fun_prop
  have hs : IsCompact S := isCompact_sphere ..
  have hp : IsCompact ((S ×ˢ S) ∩ {p | η ≤ oscillation i j k p}) :=
    (hs.prod hs).inter_right (isClosed_le continuous_const hc)
  have hm (x : E) : x ∈ S ↔ ‖x‖=1 := by simp [S]
  have hv : (S ×ˢ S) ∩ {p | η ≤ oscillation i j k p} ⊆ ⋃ n, U n := by
    rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,h⟩
    have hne : x ≠ y := by
      rintro rfl
      have h0 : η ≤ 0 := by simpa [oscillation] using h
      exact hη.not_ge h0
    exact mem_iUnion.mpr ⟨x-y,separate ((hm _).mp hx) ((hm _).mp hy) hne⟩
  obtain ⟨R,hR⟩ := hp.elim_finite_subcover U ho hv
  refine ⟨R,fun x y hx hy h => lt_of_not_ge fun h' => ?_⟩
  obtain ⟨n,hn,h1,h2⟩ := mem_iUnion₂.mp (hR (a:=(x,y))
    ⟨⟨(hm x).mpr hx,(hm y).mpr hy⟩,h'⟩)
  exact h2.not_ge (h n hn h1)

def ray (g : E) := ‖g‖⁻¹ • g

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ray_norm {g : E} (hg : g ≠ 0) : ‖ray g‖=1 := by
  rw [ray,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀]
  exact norm_ne_zero_iff.mpr hg

omit [MeasurableSpace E] [BorelSpace E] in
theorem level_exact (i : E) {g : E} (hg : g ≠ 0) :
    score i g = rescale E g * level i (ray g) := by
  have : Nontrivial E := ⟨_,_,hg⟩
  have hd := (dim_bounds (E:=E) Module.finrank_pos).1
  rw [rescale,level,score,score,ray,real_inner_smul_left]
  have h := norm_pos_iff.mpr hg
  field_simp

end BOne.Gauss
