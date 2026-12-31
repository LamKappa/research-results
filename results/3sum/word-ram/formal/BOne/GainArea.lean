import BOne.GainMotion

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! Uniform endpoint estimate. The two linear pieces contribute
exactly d²/(2(1+d)(2+d)) before multiplication by the slope floor. -/

variable {F D : ℝ → ℝ → ℝ} {h d b : ℝ} (hf : Segment F) (hh : 0 < h)
    (m : Motion F h D) (hd : 0 < d)
def start (d : ℝ) : ℝ := 1/(1+d)
def peak (d : ℝ) : ℝ := 2/(2+d)

include hd

theorem splits : 0 < start d ∧ start d < peak d ∧ peak d < 1 := by
  unfold start peak
  refine ⟨by positivity,(div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_,
    (div_lt_one (by positivity)).mpr ?_⟩ <;> linarith

theorem area (b : ℝ) :
    (1+d)*b*(peak d^2-start d^2)/2 + (-b)*(peak d-start d) +
    ( -b*(1^2-peak d^2)/2 + b*(1-peak d)) = b*d^2/(2*(1+d)*(2+d)) := by
  unfold start peak
  field_simp
  ring

include hf hh m

theorem endpoint (hb : 0 ≤ b)
    (floor : ∀ v ∈ Icc (start d) 1, b ≤ g (F v) h) :
    b*d^2/(2*(1+d)*(2+d)) ≤ twist D d 1 := by
  obtain ⟨x0,xy,y1⟩ := splits hd
  have xu := xy.trans y1
  have base := twist_le m hd le_rfl xu.le x0.le 0 0 (by
    intro v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans xu⟩
    simpa using bend_pos (hf.1 v (Ioo_subset_Icc_self hv')) hh hv' hd)
  have hh' (v) (hv : v ∈ Ioo (start d) 1) :
      min ((1+d)*v-1) (1-v)*b ≤ bend (F v) h v d := by
    have hw : v ∈ Ioo (0:ℝ) 1 := ⟨x0.trans hv.1,hv.2⟩
    have h0 := (div_lt_iff₀ (by positivity : 0 < 1+d)).mp hv.1
    exact tent (hf.1 v (Ioo_subset_Icc_self hw)) hh hw hd (by linarith only [h0])
      hb (floor v (Ioo_subset_Icc_self hv))
  have left := twist_le m hd x0.le y1.le xy.le ((1+d)*b) (-b) (by
    intro v hv
    have he := hh' v ⟨hv.1,hv.2.trans y1⟩
    have hl := (lt_div_iff₀ (by positivity : 0 < 2+d)).mp hv.2
    rw [min_eq_left (by linarith only [hl])] at he
    linarith only [he])
  have right := twist_le m hd (x0.trans xy).le le_rfl y1.le (-b) b (by
    intro v hv
    have he := hh' v ⟨xy.trans hv.1,hv.2⟩
    have hl := (div_lt_iff₀ (by positivity : 0 < 2+d)).mp hv.1
    rw [min_eq_right (by linarith only [hl])] at he
    linarith only [he])
  have e : twist D d 0 = 0 := by simp [twist,m.zero d hd,m.zero (d/2) (by positivity)]
  rw [←area hd]
  linarith only [base,left,right,e]

theorem two_sided (hb : 0 ≤ b) (h0 : 0 < g (F 0) h)
    (floor : ∀ v ∈ Icc (start d) 1, b ≤ g (F v) h) :
    2*g (F 0) h*b ≤ (M F h)^2*((1+d)*(2+d)) := by
  have hl := mul_le_mul_of_nonneg_left (endpoint hf hh m hd hb floor)
    (by positivity : 0 ≤ 4*g (F 0) h)
  have hm := m.endpt d hd
  have hh' := delta_bounds hf hh m hd
  have h1 := (sq_le_sq₀ hh'.1 (hh'.1.trans hh'.2)).mpr hh'.2
  have ht := hl.trans (hm.trans h1)
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at ht
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
  linarith only [ht]

end BOne.Gain
