import RP.SF85.AucAccount
namespace Rates.Desk
open Finset
variable {I : Type} (m : Desk I)
def grow (s v : I → ℚ) := fun i => min J (s i + m.step*v i)

def Weights (v : I → ℚ) : Prop := ∀ i ∈ m.keys, 0 ≤ v i ∧ v i ≤ 1

theorem grow_ok {s v : I → ℚ} (hs : pricesOK m s) (hv : m.Weights v) :
    pricesOK m (m.grow s v) :=
  fun _ hi => ⟨le_min Jpos.le (add_nonneg (hs _ hi).1
    (mul_nonneg m.step_pos.le (hv _ hi).1)), min_le_left ..⟩

theorem grow_step (s : I → ℚ) {v : I → ℚ} (hv : m.Weights v)
    {i : I} (hi : i ∈ m.keys) :
    m.grow s v i ≤ s i + m.step := by
  have ht := mul_le_of_le_one_right m.step_pos.le (hv i hi).2
  exact (min_le_right ..).trans (add_le_add le_rfl ht)

private theorem bounded_sq (s t a v : ℚ) (hj : t ≤ J) (hv : 0 ≤ v) (hu : v ≤ 1) :
    (min J (s+a*v)-t)^2 ≤ (s-t)^2+2*a*(s-t)*v+a^2 := by
  have ht : (min J (s+a*v)-t)^2 ≤ (s+a*v-t)^2 := by
    rcases le_total J (s+a*v) with h|h
    · rw [min_eq_left h]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ J+(s+a*v)-2*t by linarith only [hj,h])]
    · rw [min_eq_right h]
  have hb : 0 ≤ 1-v^2 := by nlinarith only [hv,hu]
  linarith only [ht,mul_nonneg (sq_nonneg a) hb]

theorem lower_fee {s v : I → ℚ} (hs : pricesOK m s)
    (farValue : ∀ i ∈ m.keys, m.far i = true → v i = ε)
    {i : I} (hi : i ∈ m.keys) :
    2/ε*m.fee (m.grow s v) i ≤ 2/ε*m.fee s i - 2*m.step*m.fee s i := by
  have hy := (m.positive i hi).le
  have ht : 0 ≤ 2/ε := by norm_num [ε]
  by_cases hp : m.far i = true
  · have he : J-s i ≤ 1 := by linarith only [(hs _ hi).1,Jone]
    have h₀ := mul_nonneg m.step_pos.le eps_pos.le
    have h₂ : m.step*ε ≤ 1 :=
      (mul_le_of_le_one_left eps_pos.le (m.step_small.trans eps_small)).trans eps_small
    have hc : J-m.grow s v i ≤ (1-m.step*ε)*(J-s i) := by
      unfold grow
      rw [farValue i hi hp]
      rcases le_total J (s i + m.step*ε) with e|e
      · rw [min_eq_left e, sub_self]
        exact mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr (hs _ hi).2)
      · rw [min_eq_right e]
        linarith only [mul_le_of_le_one_right h₀ he]
    simp only [fee,hp,ite_true]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hy) ht).trans
    apply Eq.le
    have := eps_pos
    field_simp
  · simp [fee,hp]

theorem price_gain {s v w : I → ℚ} (hs : pricesOK m s) (hv : m.Weights v)
    (hw : m.tight w) (hr : ∀ i ∈ m.keys, m.far i = true → v i = ε)
    {i : I} (hi : i ∈ m.keys) :
    m.node (m.grow s v) w i ≤ m.node s w i +
        2*m.step*((s i*m.y i-J*w i)*v i-m.fee s i)+m.step^2*m.y i := by
  have hy := m.positive i hi
  let t := J*w i/m.y i
  have he : m.y i * t = J*w i := by
    unfold t
    field_simp
  have h0 := bounded_sq (s i) t m.step (v i) (m.boundary hw hi).2 (hv i hi).1 (hv i hi).2
  have h₁ := mul_le_mul_of_nonneg_left h0 hy.le
  have h₂ := m.lower_fee hs hr hi
  change m.y i*(min J (s i+m.step*v i)-t)^2+_ ≤ (m.y i*(s i-t)^2+_) + _ + _
  linarith only [h₁,h₂,congrArg (fun a => 2*m.step*a*v i) he]

theorem grow_total {s v w : I → ℚ} {B : ℚ}
    (hs : pricesOK m s) (hb : m.ReplyBound s v w B)
    (hw : m.tight w) (hr : ∀ i ∈ m.keys, m.far i = true → v i = ε) :
    m.pot (m.grow s v) w ≤ m.pot s w + 2*m.step*(B+2*ε*m.Y) := by
  have h := sum_le_sum (s:=m.keys) fun i hi => m.price_gain hs hb.1 hw hr hi
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib] at h
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m.step_small m.volume.le)
    m.step_pos.le
  have hp := mul_nonneg m.step_pos.le (mul_nonneg eps_pos.le m.volume.le)
  apply h.trans
  rw [show (∑ i ∈ m.keys, m.y i)=m.Y from rfl]
  unfold pot
  linarith only [hu,hp,mul_le_mul_of_nonneg_left hb.2 m.step_pos.le]

end Rates.Desk
