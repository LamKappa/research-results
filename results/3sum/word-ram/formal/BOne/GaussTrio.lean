import BOne.GaussInclusion

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {u v w : E} {a b c : ℝ}

structure Diagram (u v w : E) (a b c : ℝ) : Prop where
  hu : ‖u‖=1
  hv : ‖v‖=1
  hw : ‖w‖=1
  ha : ⟪v,w⟫= -cos a
  hb : ⟪w,u⟫= -cos b
  hc : ⟪u,v⟫= -cos c

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Diagram.cycle (d : Diagram u v w a b c) : Diagram v w u b c a :=
  ⟨d.hv,d.hw,d.hu,d.hb,d.hc,d.ha⟩

theorem upper_int (u v w : E) (x y z : ℝ) :
    Integrable (fun g => upper ⟪g,u⟫ ⟪g,v⟫ ⟪g,w⟫ x y z) (stdGaussian E) :=
  three_int (hit_score u x) (hit_score v y) (hit_score w z)
    (joint_score v w y z) (joint_score w u z x) (joint_score u v x y)

theorem Diagram.eval (d : Diagram u v w a b c) (x y z : ℝ) :
    (∫ g, upper ⟪g,u⟫ ⟪g,v⟫ ⟪g,w⟫ x y z ∂stdGaussian E) = expected x y z a b c := by
  unfold upper
  rw [three_integral (hit_score u x) (hit_score v y) (hit_score w z)
      (joint_score v w y z) (joint_score w u z x) (joint_score u v x y),
    joint_law d.hv d.hw d.ha,joint_law d.hw d.hu d.hb,joint_law d.hu d.hv d.hc,
    marginal d.hu,marginal d.hv,marginal d.hw,probReal_univ]
  rfl

theorem Diagram.nn (d : Diagram u v w a b c) (x y z : ℝ) : 0 ≤ expected x y z a b c := by
  rw [←d.eval]
  exact integral_nonneg fun _ => (empty_bound ..).1.trans (empty_bound ..).2

theorem Diagram.bound (d : Diagram u v w a b c) (x y z : ℝ) :
    (∫ g, void ⟪g,u⟫ ⟪g,v⟫ ⟪g,w⟫ x y z ∂stdGaussian E) ≤ expected x y z a b c := by
  rw [←d.eval]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => (empty_bound ..).1)
    (upper_int ..) (Eventually.of_forall fun _ => (empty_bound ..).2)

theorem Diagram.exact (d : Diagram u v w a b c) {i j k : ℝ}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hb : i • u+j • v+k • w=0)
    {x y z : ℝ} (hs : 0 ≤ i*x+j*y+k*z) :
    (∫ g, void ⟪g,u⟫ ⟪g,v⟫ ⟪g,w⟫ x y z ∂stdGaussian E) = expected x y z a b c := by
  rw [←d.eval]
  apply integral_congr_ae
  filter_upwards with g
  apply no_three hi hj hk
  have h := congrArg (fun u => ⟪g,u⟫) hb
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right] at h
  exact h.trans_le hs

end BOne.Gauss
