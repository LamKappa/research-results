import BOne.BendRegular

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! The two one-variable penalty terms. The dimension argument
enters through a continuous extension at zero. -/
variable {d p q k t T U a b x y ε : ℝ}

def value (d x : ℝ) := -kernel d (x^2)
def grad (d x : ℝ) := x*density (trim d) (x^2)
def curve (d x : ℝ) :=
  density (trim d) (x^2) * (1-Gauss.slope (trim d) (x^2))

theorem grad_diff (d x : ℝ) : HasDerivAt (value d) (grad d x) x := by
  have he : value d=(fun y => -radial (trim d) (y^2)) := by
    ext y
    rw [value,kernel,max_eq_right (sq_nonneg _)]
  rw [he]
  have hx : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    simpa using! (hasDerivAt_id' x).pow 2
  have h := ((diff (in_trim d).1 (sq_nonneg x)).comp (h:=fun y : ℝ => y^2) x hx).neg
  convert! h using 1
  rw [grad]
  ring

theorem curve_diff (d x : ℝ) : HasDerivAt (grad d) (curve d x) x := by
  have hx : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    simpa using! (hasDerivAt_id' x).pow 2
  have h := (hasDerivAt_id' x).mul ((density_deriv (in_trim d).1 (sq_nonneg x)).comp (h:=fun y : ℝ => y^2) x hx)
  convert! h using 1
  simp only [curve,Gauss.slope,Function.comp_apply]
  have := (in_trim d).1
  field_simp
  ring

theorem grad_cont : Continuous (fun x : ℝ × ℝ => grad x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have h : 0 < 1+trim v.1*v.2^2 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (in_trim _).1 (sq_nonneg _))
  have hc : Continuous (fun x : ℝ × ℝ => (trim x.1,x.2^2)) := by unfold trim;fun_prop
  exact continuousAt_snd.mul ((density_cont h).comp (x:=v)
    (f:=fun x : ℝ × ℝ => (trim x.1,x.2^2)) hc.continuousAt)

theorem curve_cont : Continuous (fun x : ℝ × ℝ => curve x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have h : 0 < 1+trim v.1*v.2^2 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (in_trim _).1 (sq_nonneg _))
  have hc : Continuous (fun x : ℝ × ℝ => (trim x.1,x.2^2)) := by unfold trim;fun_prop
  apply ContinuousAt.mul ((density_cont h).comp (x:=v)
    (f:=fun x : ℝ × ℝ => (trim x.1,x.2^2)) hc.continuousAt)
  have hs : ContinuousAt (fun x : ℝ × ℝ => trim x.1) v := by unfold trim;fun_prop
  unfold Gauss.slope
  fun_prop (disch:=exact h.ne')

theorem grad_lim {I : Type*} {l : Filter I} {f g : I → ℝ}
    (hf : Tendsto f l (𝓝 d)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => grad (f i) (g i)) l (𝓝 (grad d x)) :=
  (grad_cont.tendsto (d,x)).comp (hf.prodMk_nhds hg)

theorem curve_lim {I : Type*} {l : Filter I} {f g : I → ℝ}
    (hf : Tendsto f l (𝓝 d)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => curve (f i) (g i)) l (𝓝 (curve d x)) :=
  (curve_cont.tendsto (d,x)).comp (hf.prodMk_nhds hg)

end BOne.Bend
