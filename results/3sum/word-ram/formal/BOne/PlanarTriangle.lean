import BOne.AxisCore
import BOne.MedianStationary
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 860000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Planar
open OAI.HyperbolicObstruction Word3 Radial Axis Filter WithLp

/-! Balanced trial vectors. The original transverse radii can vanish,
and no nondegeneracy is required of the balancing triangle. -/
abbrev Plane := WithLp 2 (ℝ × ℝ)
def point (s t : ℝ) : Plane := toLp 2 (s,t)

theorem pair (s t u v : ℝ) : ⟪point s t,point u v⟫ = s*u+t*v := by
  simp [point,WithLp.prod_inner_apply,mul_comm]
theorem sq (s t : ℝ) : ‖point s t‖^2=s^2+t^2 := by
  rw [←real_inner_self_eq_norm_sq,pair,pow_two,pow_two]

theorem make {a b c : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a ≤ b+c) (h2 : b ≤ c+a) (h3 : c ≤ a+b) :
    ∃ u v w : Plane, ‖u‖^2=a^2 ∧ ‖v‖^2=b^2 ∧ ‖w‖^2=c^2 ∧ u+v+w=0 := by
  rcases ha.eq_or_lt with e|e
  · subst a
    have he : b=c := by linarith
    refine ⟨0,point b 0,-point b 0,by simp,?_,?_,by simp⟩
    · simp [sq]
    rw [norm_neg,sq,he];ring
  let d := (c^2-a^2-b^2)/(2*a)
  have he : 2*a*d=c^2-a^2-b^2 := mul_div_cancel₀ _ (by positivity)
  have lo : (a-b)^2 ≤ c^2 := sq_le_sq.mpr
    ((abs_le.mpr ⟨by linarith,by linarith⟩).trans (le_abs_self _))
  have hi := pow_le_pow_left₀ hc h3 2
  have hq : d^2 ≤ b^2 := by
    have h1 : -b ≤ d := by apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a);linarith only [lo,he]
    have h2 : d ≤ b := by apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a);linarith only [hi,he]
    exact sq_le_sq.mpr ((abs_le.mpr ⟨h1,h2⟩).trans (le_abs_self _))
  let u := point a 0
  let v := point d (Real.sqrt (b^2-d^2))
  have hu : ‖u‖^2 = a^2 := by rw [sq];ring
  have hv : ‖v‖^2 = b^2 := by rw [sq,Real.sq_sqrt (sub_nonneg.mpr hq)];ring
  refine ⟨u,v,-(u+v),hu,hv,?_,by simp⟩
  rw [norm_neg,norm_add_sq_real,hu,hv,show ⟪u,v⟫=a*d+0*_ from pair _ _ _ _]
  linarith only [he]

variable {X : Type} [MetricSpace X] {T : ConeData X} {a b c : ℝ} {x y z : X}

theorem bound (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : Median.stationary T a b c x y z) :
    a*dist T.vertex x ≤ b*dist T.vertex y+c*dist T.vertex z := by
  have hx : 0 ≤ dist T.vertex x := dist_nonneg
  rcases hx.eq_or_lt with h|h
  · rw [←h,mul_zero];positivity
  have he := e x
  rw [T.pairing_self,ConeData.normSq] at he
  apply le_of_mul_le_mul_right _ h
  linarith only [he,mul_le_mul_of_nonneg_left (Axis.lower T y x) hb.le,
    mul_le_mul_of_nonneg_left (Axis.lower T z x) hc.le]

theorem balance (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : Median.stationary T a b c x y z) :
    ∃ u v w : Plane, ‖u‖^2=T.normSq x ∧ ‖v‖^2=T.normSq y ∧ ‖w‖^2=T.normSq z ∧
      a • u+b • v+c • w=0 := by
  have e1 := bound ha hb hc e
  have e2 := bound hb hc ha (T:=T) (x:=y) (y:=z) (z:=x) fun u => by linarith only [e u]
  have e3 := bound hc ha hb (T:=T) (x:=z) (y:=x) (z:=y) fun u => by linarith only [e u]
  obtain ⟨u,v,w,hu,hv,hw,he⟩ := make (by positivity) (by positivity) (by positivity) e1 e2 e3
  refine ⟨a⁻¹ • u,b⁻¹ • v,c⁻¹ • w,?_,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,hu,
      ←mul_pow,inv_mul_cancel_left₀ ha.ne'];rfl
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,hv,
      ←mul_pow,inv_mul_cancel_left₀ hb.ne'];rfl
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,hw,
      ←mul_pow,inv_mul_cancel_left₀ hc.ne'];rfl
  rwa [smul_inv_smul₀ ha.ne',smul_inv_smul₀ hb.ne',smul_inv_smul₀ hc.ne']

end BOne.Planar
