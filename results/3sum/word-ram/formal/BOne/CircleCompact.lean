import BOne.CirclePeak

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Radial Word3
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X}
  {a b c m r s t : ℝ} {σ ρ d : ℝ}
variable {M : Model K X} {A : Prices.Atlas K X}

/-! Compactness only in six real parameters and the scalar multiplier.
There is no compactness assumption on the cone. -/
abbrev Triple := ℝ × ℝ × ℝ
abbrev State := ℝ × Triple × Triple
def lengths := {u : Triple | 0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2 ∧ u.1+u.2.1+u.2.2=1}

theorem radii_compact : IsCompact lengths := by
  have h : IsClosed lengths := by
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
      ((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
      (isClosed_eq (by fun_prop : Continuous (fun u : Triple => u.1 + u.2.1+u.2.2)) continuous_const)))
  apply IsCompact.of_isClosed_subset (show IsCompact (Icc (0:Triple) (1,1,1)) from isCompact_Icc) h
  rintro ⟨r,s,t⟩ ⟨hr,hs,ht,he⟩
  simp only at hr hs ht he
  exact ⟨⟨hr,hs,ht⟩,⟨by linarith,by linarith,by linarith⟩⟩

def parameter (f : Fan T) (m : ℝ) :=
  {u : Triple | Legal m u.1 u.2.1 u.2.2 ∧ f.OK u.1 u.2.1 u.2.2}

theorem angle_closed (m : ℝ) (f : Triple → ℝ) (hf : Continuous f) :
    IsClosed {u | Angle m (f u)} := by
  have he : {u | Angle m (f u)} =
      {u | 0 ≤ f u} ∩ ({u | f u ≤ π/2} ∩ {u | m ≤ sin (f u)}) := by
    ext u
    exact ⟨fun h => ⟨h.lo,h.hi,h.margin⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  rw [he]
  exact (isClosed_le continuous_const hf).inter
    ((isClosed_le hf continuous_const).inter (isClosed_le continuous_const (continuous_sin.comp hf)))

variable (f : Fan T)
theorem weights_closed :
    IsClosed {u : Triple | f.OK u.1 u.2.1 u.2.2} := by
  unfold Fan.OK Fan.holds Median.stationary
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun w => isClosed_le (by fun_prop) continuous_const

theorem parameter_compact (f : Fan T) (m : ℝ) : IsCompact (parameter f m) := by
  let S := {u : Triple | Legal m u.1 u.2.1 u.2.2}
  have eq : S = {u : Triple | Angle m u.1} ∩ ({u | Angle m u.2.1} ∩
      ({u | Angle m u.2.2} ∩ {u | u.1+u.2.1+u.2.2=π})) := by
    ext u
    exact ⟨fun h => ⟨h.x,h.y,h.z,h.sum⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  have hc : IsClosed S := by
    rw [eq]
    exact (angle_closed m _ continuous_fst).inter
      ((angle_closed m _ (continuous_fst.comp continuous_snd)).inter
      ((angle_closed m _ (continuous_snd.comp continuous_snd)).inter
      (isClosed_eq (by fun_prop) continuous_const)))
  refine IsCompact.of_isClosed_subset
    (show IsCompact (Icc (0:Triple) (π/2,π/2,π/2)) from isCompact_Icc)
    (hc.inter (weights_closed f)) ?_
  intro u h
  exact ⟨⟨h.1.x.lo,h.1.y.lo,h.1.z.lo⟩,⟨h.1.x.hi,h.1.y.hi,h.1.z.hi⟩⟩

theorem charge_cont (A : Prices.Atlas K X) :
    ContinuousOn (fun u : Triple => f.charge A u.1 u.2.1 u.2.2) lengths := by
  let v := fun (u : Triple) => ![T.scale u.1 f.x,T.scale u.2.1 f.y,T.scale u.2.2 f.z]
  have hv : ContinuousOn v lengths := by
    refine continuousOn_pi.mpr ?_
    intro i
    fin_cases i
    · exact (scale_continuous T f.x).comp continuous_fst.continuousOn (fun _ h => h.1)
    · exact (scale_continuous T f.y).comp (continuous_fst.comp continuous_snd).continuousOn
        (fun _ h => h.2.1)
    exact (scale_continuous T f.z).comp (continuous_snd.comp continuous_snd).continuousOn
      (fun _ h => h.2.2.1)
  simp_rw [f.charge_eq]
  exact (rate_continuous T A).comp_continuousOn hv

def allowed (m σ : ℝ) := (Icc 0 σ) ×ˢ ((parameter f m) ×ˢ lengths)
def error (A : Prices.Atlas K X) (u : State) :=
  code u.2.1.1 u.2.1.2.1 u.2.1.2.2 u.2.2.1 u.2.2.2.1 u.2.2.2.2 u.1
    (f.charge A u.2.2.1 u.2.2.2.1 u.2.2.2.2)

theorem compact_bad (m σ ρ : ℝ) (A : Prices.Atlas K X) :
    IsCompact {u ∈ allowed f m σ | ρ ≤ error f A u} := by
  have hc : IsCompact (allowed f m σ) :=
    isCompact_Icc.prod ((parameter_compact f m).prod radii_compact)
  have he : ContinuousOn (error f A) (allowed f m σ) := by
    have ht : ContinuousOn (fun u : State => f.charge A u.2.2.1 u.2.2.2.1 u.2.2.2.2)
        (allowed f m σ) := (charge_cont f A).comp
      (continuous_snd.comp continuous_snd).continuousOn (fun _ h => h.2.2)
    unfold error code P chord
    fun_prop
  exact hc.of_isClosed_subset (hc.isClosed.isClosed_le continuousOn_const he) (fun _ h => h.1)

end BOne.Circle
