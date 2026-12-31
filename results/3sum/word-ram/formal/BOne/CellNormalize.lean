import BOne.CellFlatScale

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Reduction to positive cell mass, unit transverse directions and
positive, normalized, stationary weights. -/
open Planar
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def Comparison (K : Type) [Field K] :=
  ∀ {X E : Type} [MetricSpace X] [CompleteSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    ∀ (M : Model K X) (H : Frame M.T E) (N : Finset E) (e : E),
    ‖e‖=1 → 0 < mass N e → ∀ (x y z : X) (u v w : Plane) (a b c : ℝ),
      Data H x y z u v w a b c →
      M.T.normSq x=1 → M.T.normSq y=1 → M.T.normSq z=1 → a+b+c=1 →
      ∀ i j k : E, realThree M.cat M.A H N e x y z i j k ≤ flatThree N e u v w i j k

variable {M : Model K X} {H : Frame M.T E} {x y z : X} {u v w : Plane} {a b c : ℝ}

theorem max_probe (fl : Flat K) (M : Model K X) (H : Frame M.T E)
    (N : Finset E) (e : E) (S : Finset X) :
    probe H M.A N e S ≤ mass N e := by
  rw [←empty_eval H M.cat fl M.disc M.hom]
  unfold probe
  rw [union_empty]
  exact j_mono M.A M.T M.disc (mem_insert_self ..) subset_union_left _

omit [BorelSpace E] in
theorem flat_nonneg (N : Finset E) (e : E) (S : Finset (Planar.Product E)) :
    0 ≤ flatProbe N e S :=
  mul_nonneg (Real.sqrt_nonneg _) (MeasureTheory.integral_nonneg (fun _ => le_max_right ..))

theorem unit_step {S : ConeData X} (x : X) (hx : 0 < S.normSq x) :
    ∃ r : ℝ, 0 < r ∧ S.normSq (S.scale r x)=1 := by
  have h := Real.sqrt_pos.mpr hx
  refine ⟨_,inv_pos.mpr h,?_⟩
  rw [S.normSq_scale (by positivity),inv_pow,Real.sq_sqrt hx.le,inv_mul_cancel₀ hx.ne']

variable [CompleteSpace X]

theorem normalize (Q : Comparison K) (fl : Flat K) (D : Data H x y z u v w a b c)
    (N : Finset E) (e : E) (he : ‖e‖=1) (i j k : E) :
    realThree M.cat M.A H N e x y z i j k ≤ flatThree N e u v w i j k := by
  rcases le_or_gt (mass N e) 0 with hm|hm
  · exact (max_probe fl M H N e _).trans (hm.trans (flat_nonneg _ _ _))
  rcases (M.T.normSq_nonneg x).eq_or_lt with h0|h0
  · exact (D.zero M.cat fl M.disc M.hom N e i j k h0.symm).le
  rcases (M.T.normSq_nonneg y).eq_or_lt with h1|h1
  · have h := D.cycle.zero M.cat fl M.disc M.hom N e j k i h1.symm
    rw [real_cycle,flat_cycle] at h
    exact h.le
  rcases (M.T.normSq_nonneg z).eq_or_lt with h2|h2
  · have h := D.cycle.cycle.zero M.cat fl M.disc M.hom N e k i j h2.symm
    rw [real_cycle,real_cycle,flat_cycle,flat_cycle] at h
    exact h.le
  obtain ⟨r,hr,hx⟩ := unit_step x h0
  obtain ⟨s,hs,hy⟩ := unit_step y h1
  obtain ⟨t,ht,hz⟩ := unit_step z h2
  have d := D.scale hr hs ht
  let L := a/r+b/s+c/t
  have hL : 0 < L := add_pos (add_pos d.ha d.hb) d.hc
  have D' := d.mult (inv_pos.mpr hL)
  have he' : L⁻¹*(a/r) + L⁻¹*(b/s) + L⁻¹*(c/t) = 1 := by
    rw [←mul_add,←mul_add]
    exact inv_mul_cancel₀ hL.ne'
  have h := Q M H N e he hm _ _ _ _ _ _ _ _ _ D' hx hy hz he' (r • i) (s • j) (t • k)
  rwa [real_scale _ M.disc _ _ _ _ _ _ _ _ _ hr hs ht,
    flat_scale _ _ _ _ _ _ _ _ hr hs ht] at h

end BOne.Cell
