import DD.Moments
import DD.Comparison
namespace DD.Price
open Clock
noncomputable section

theorem decreases {a b t : ℝ} (lt : a ≤ b) (ht : 0 ≤ t) : decay b t ≤ decay a t :=
  Real.exp_monotone (neg_le_neg (mul_le_mul_of_nonneg_right lt ht))

theorem tangent (a b t : ℝ) :
    decay a t + (a-b)*(t*decay a t) ≤ decay b t := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((a-b)*t)) (decay_pos a t).le
  have eq : decay a t * Real.exp ((a-b)*t) = decay b t := by
    unfold decay; rw [← Real.exp_add,show -(a*t)+(a-b)*t = -(b*t) by ring]
  rw [eq] at h
  linarith

theorem chord {a x b : ℝ} (l : a ≤ x) (r : x ≤ b) (t : ℝ) :
    (b-a)*decay x t ≤ (b-x)*decay a t + (x-a)*decay b t := by
  have p := mul_le_mul_of_nonneg_left (tangent x a t) (sub_nonneg.mpr r)
  have q := mul_le_mul_of_nonneg_left (tangent x b t) (sub_nonneg.mpr l)
  linarith only [p,q]

theorem lower_curve {a b t : ℝ} (h : b ≤ a) (ht : 0 ≤ t) :
    decay a t + (a-b)*(t*decay a t) + ((a-b)^2/2)*(t^2 * decay a t) ≤ decay b t := by
  have x := Real.quadratic_le_exp_of_nonneg (mul_nonneg (sub_nonneg.mpr h) ht)
  have y := mul_le_mul_of_nonneg_left x (decay_pos a t).le
  have eq : decay a t * Real.exp ((a-b)*t) = decay b t := by
    unfold decay; rw [← Real.exp_add,show -(a*t)+(a-b)*t = -(b*t) by ring]
  rw [eq] at y
  linarith only [y]

/-- The Taylor remainder of exp on either side is bounded below by
half the square times the smaller endpoint exponential. -/
theorem exp_down {z : ℝ} (hz : 0 ≤ z) :
    1-z + z^2/2 * decay 1 z ≤ decay 1 z := by
  let f := fun t => decay 1 t - (1-t) - t^2/2 * decay 1 t
  have der (t : ℝ) : HasDerivAt f (1 + (t^2/2-t-1)*decay 1 t) t := by
    have a := decay_deriv 1 t
    have b := hasDerivAt_id' t
    have c := (a.sub (b.const_sub 1)).sub (((b.pow 2).div_const 2).mul a)
    unfold f
    convert c using 1
    norm_num
    ring
  have pos (t : ℝ) : 0 ≤ 1 + (t^2/2-t-1)*decay 1 t := by
    have u := tangent 1 0 t
    rw [decay_zero] at u
    linarith only [u,mul_nonneg (sq_nonneg t) (decay_pos 1 t).le]
  have f0 : f 0 = 0 := by simp [f]
  have hs : f 0 ≤ f z := monotone_of_deriv_nonneg (f:=f)
    (fun t => (der t).differentiableAt) (fun t => by rw [(der t).deriv]; exact pos t) hz
  rw [f0] at hs
  unfold f at hs
  linarith

theorem upper_curve {a b t : ℝ} (h : a ≤ b) (ht : 0 ≤ t) :
    decay a t - (b-a)*(t*decay a t) + ((b-a)^2/2)*(t^2*decay b t) ≤ decay b t := by
  have hx : decay a t * decay 1 ((b-a)*t) = decay b t := by
    unfold decay; rw [← Real.exp_add,show -(a*t)+ -(1*((b-a)*t)) = -(b*t) by ring]
  have ht' := mul_le_mul_of_nonneg_left (exp_down (mul_nonneg (sub_nonneg.mpr h) ht))
    (decay_pos a t).le
  rw [mul_add,mul_left_comm (decay a t), hx] at ht'
  linarith

variable {a x b : ℝ}

theorem I_decreasing (ha : 0 < a) (h : a ≤ b) : I b ≤ I a :=
  (I_formula (ha.trans_le h)).le (I_formula ha)
    fun _ ht => decreases h (cut_pos.le.trans ht)
theorem F_decreasing (ha : 0 < a) (h : a ≤ b) : F b ≤ F a :=
  (F_formula (ha.trans_le h)).le (F_formula ha) cut_pos.le
    fun _ ht _ => decreases h ht

theorem I_chord (ha : 0 < a) (h : a ≤ x) (k : x ≤ b) :
    (b-a)*I x ≤ (b-x)*I a + (x-a)*I b :=
  ((I_formula (ha.trans_le h)).scale _).le
    (((I_formula ha).scale _).add ((I_formula (ha.trans_le (h.trans k))).scale _))
    fun t _ => chord h k t

theorem F_chord (ha : 0 < a) (h : a ≤ x) (k : x ≤ b) :
    (b-a)*F x ≤ (b-x)*F a + (x-a)*F b :=
  ((F_formula (ha.trans_le h)).scale _).le
    (((F_formula ha).scale _).add ((F_formula (ha.trans_le (h.trans k))).scale _))
    cut_pos.le fun t _ _ => chord h k t

theorem F_left (ha : 0 < b) (h : b ≤ a) :
    F a + (a-b)*G a + ((a-b)^2/2)*J a ≤ F b := by
  have hb := ha.trans_le h
  exact (((F_formula hb).add ((G_formula hb).scale _)).add ((J_formula hb).scale _)).le
    (F_formula ha) cut_pos.le (fun _ ht _ => lower_curve h ht)

theorem F_right (ha : 0 < a) (h : a ≤ b) (k : b ≤ x) :
    F a - (b-a)*G a + ((b-a)^2/2)*J x ≤ F b := by
  have hb := ha.trans_le h
  refine (((F_formula ha).sub ((G_formula ha).scale _)).add
    ((J_formula (hb.trans_le k)).scale _)).le (F_formula hb) cut_pos.le ?_
  intro t ht _
  refine le_trans ?_ (upper_curve h ht)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (decreases k ht) (sq_nonneg t)) (by positivity))

end
end DD.Price
