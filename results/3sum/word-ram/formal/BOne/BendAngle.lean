import BOne.GaussSector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Half-angle coordinates. The variable q is signed, including
q=0, so the two directions can move without changing order conventions. -/
variable {d p q k t T U a b x y ε : ℝ}

def tip (a : ℝ) := tan (a/2)
def arc (t : ℝ) := 2*arctan t
def rad (p q t : ℝ) := (1+t^2)*(p^2/t^2+q^2)

theorem rad_nn (p q t : ℝ) : 0 ≤ rad p q t := by unfold rad;positivity

theorem arc_range (ht : 0 < t) : arc t ∈ Ioo (0:ℝ) π := by
  unfold arc
  exact ⟨mul_pos (by norm_num) (arctan_pos.mpr ht),by linarith only [arctan_lt_pi_div_two t]⟩

theorem arc_tip (ha : a ∈ Icc (0:ℝ) (π/2)) : arc (tip a)=a := by
  rw [arc,tip,arctan_tan (by linarith only [pi_pos,ha.1]) (by linarith only [ha.2,pi_pos])]
  ring

theorem tip_strict {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π/2) (h : a < b) : tip a < tip b :=
  tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith only [hb,pi_pos]) (by linarith)

theorem tip_zero : tip 0=0 := by simp [tip]
theorem tip_one : tip (π/2)=1 := by rw [tip,show π/2/2=π/4 by ring,tan_pi_div_four]

theorem tip_range (ha : a ∈ Icc (0:ℝ) (π/2)) : tip a ∈ Icc (0:ℝ) 1 := by
  constructor
  · rcases ha.1.eq_or_lt with h|h
    · rw [←h,tip_zero]
    exact tip_zero.symm.le.trans (tip_strict le_rfl ha.2 h).le
  rcases ha.2.eq_or_lt with h|h
  · rw [h,tip_one]
  exact (tip_strict ha.1 le_rfl h).le.trans_eq tip_one

theorem tips (ha : a ∈ Ioo (0:ℝ) (π/2)) (hb : b ∈ Icc (0:ℝ) a) :
    0 < tip a ∧ tip a < 1 ∧ tip b ∈ Icc (0:ℝ) (tip a) := by
  have hh : b ≤ π/2 := hb.2.trans ha.2.le
  refine ⟨tip_zero.symm.trans_lt (tip_strict le_rfl ha.2.le ha.1),
    (tip_strict ha.1.le le_rfl ha.2).trans_eq tip_one,(tip_range ⟨hb.1,hh⟩).1,?_⟩
  rcases hb.2.eq_or_lt with rfl|h
  · exact le_rfl
  exact (tip_strict hb.1 ha.2.le h).le

theorem arc_cos (t : ℝ) : cos (arc t)=(1-t^2)/(1+t^2) := by
  rw [arc,cos_two_mul,cos_arctan,one_div,inv_pow,sq_sqrt (by positivity)]
  field_simp
  ring

theorem arc_sin (t : ℝ) : sin (arc t)=2*t/(1+t^2) := by
  rw [arc,sin_two_mul,sin_arctan,cos_arctan]
  field_simp
  nlinarith only [congrArg (· * (2*t)) (sq_sqrt (show 0 ≤ 1+t^2 by positivity))]

theorem arc_rad (ht : 0 < t) (p q : ℝ) : radius (arc t) (p+q) (p-q)=rad p q t := by
  rw [radius,cut,arc_sin,arc_cos,rad]
  field_simp
  ring

end BOne.Bend
