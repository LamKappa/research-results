import RP.Receipt.Dues
namespace Rates
open Relay (Unit mix mixMono mixLeft mixRight mixSelf mixMin mixMax mixExist)
namespace Window
variable {a x y : ℚ} {w : Window} {q r : Response} {o : Option Plan} {t : Plan}


def blend (a : ℚ) (q r : Response) : Response :=
  ⟨mix a q.v r.v,mix a q.l r.l,mix a q.t r.t⟩

theorem blend_range (ha : Unit a) (hq : w.range q) (hr : w.range r) :
    w.range (blend a q r) := by
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8⟩ := hq
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := hr
  refine ⟨mixLeft ha q1 r1,mixRight ha q2 r2,mixLeft ha q3 r3,mixRight ha q4 r4,
    mixLeft ha q5 r5,mixMono ha q6 r6,?_,?_⟩
  · intro hp
    simp only [blend,(q7 hp).1,(r7 hp).1,(q7 hp).2,(r7 hp).2,mixSelf,and_self]
  intro hp
  simp only [blend,q8 hp,r8 hp,mixSelf]

theorem blend_e (w : Window) (a x y : ℚ) :
    w.e (mix a x y) = mix a (w.e x) (w.e y) := by
  unfold e
  cases w.state <;> simp only [mix] <;> ring

theorem blend_g (w : Window) (a x y : ℚ) :
    w.g (mix a x y) = mix a (w.g x) (w.g y) := by
  unfold g
  split
  · unfold mix; ring
  rw [mixSelf]

theorem blend_credit (w : Window) (a x y : ℚ) :
    w.credit (mix a x y) = mix a (w.credit x) (w.credit y) := by
  unfold credit
  split
  · exact w.blend_g ..
  rw [mixSelf]

theorem blend_cash (ha : Unit a) (hq : w.cash x q) (hr : w.cash y r) :
    w.cash (mix a x y) (blend a q r) := by
  obtain ⟨q1,q2,q3⟩ := hq
  obtain ⟨r1,r2,r3⟩ := hr
  refine ⟨?_,?_,?_⟩
  · have heq : p-w.credit (mix a x y) = mix a (p-w.credit x) (p-w.credit y) := by
      rw [blend_credit]
      unfold mix
      ring
    rw [heq]
    have bound := mul_le_mul_of_nonneg_left
      (mixMax (x:=p-w.credit x) (y:=p-w.credit y) ha 0) Qpos.le
    have h₁ := mixMono ha q1 r1
    simp only [blend,mix] at bound h₁ ⊢
    linarith only [bound,h₁]
  · rw [blend_g]
    have h₂ := mixMono ha q2 r2
    simp only [blend,mix] at h₂ ⊢
    linarith only [h₂]
  rw [blend_g,min_comm p (mix ..)]
  have h₃ := mixMono ha q3 r3
  have bound := mul_le_mul_of_nonneg_left
    (mixMin (x:=w.g x) (y:=w.g y) ha p) Qpos.le
  rw [min_comm (w.g x) p,min_comm (w.g y) p] at bound
  simp only [blend,mix] at bound h₃ ⊢
  linarith only [bound,h₃]

theorem blend_H (w : Window) (a : ℚ) (q r : Response) :
    w.H (blend a q r)=mix a (w.H q) (w.H r) := by
  simp only [H,blend,mix]
  ring
theorem blend_B (w : Window) (a : ℚ) (q r : Response) :
    w.B (blend a q r)=mix a (w.B q) (w.B r) := by
  simp only [B,blend,mix]
  ring
theorem blend_I (w : Window) (ha : Unit a) (q r : Response) :
    mix a (w.I q) (w.I r) ≤ w.I (blend a q r) := by
  unfold I
  rw [blend_H,blend_B]
  exact le_min (mixMono ha (min_le_left ..) (min_le_left ..))
    (mixMono ha (min_le_right ..) (min_le_right ..))

theorem blend_I' (w : Window) (ha : Unit a) (q r : Response) :
    mix a (w.I' q) (w.I' r) ≤ w.I' (blend a q r) := by
  have heq (x y b : ℚ) : mix a x y-b=mix a (x-b) (y-b) := by unfold mix;ring
  unfold I'
  rw [blend_H,blend_B,heq,heq]
  exact le_min (mixMono ha (min_le_left ..) (min_le_left ..))
    (mixMono ha (min_le_right ..) (min_le_right ..))

end Window
end Rates
