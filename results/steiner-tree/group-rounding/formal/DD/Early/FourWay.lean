import DD.Early.Mix
import DD.Budget.Dawn

namespace DD.Early.Site
open KSum Price Clock Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {c : Site V}

set_option maxHeartbeats 1200000 in
theorem OK.crossed (h : c.OK A) (l σ : ℝ) :
    A.mean l (fun S => A.mean l (fun T => c.mixed l σ S T)) =
      q l^2 * c.anchor l + (1-σ)*p l^2*q l^2*c.flow A l + σ*p l^2*q l^3*c.o := by
  simp only [mixed,Lin.add,Lin.sub,Lin.mul,Lin.times,hit_law h.part.left,
    hit_law h.part.right,nohit_law h.part.left,nohit_law h.part.right]
  unfold anchor flow;ring

theorem OK.mixed_bound (h : c.OK A) {l σ : ℝ} (hl : 0 ≤ l) (z : 0 ≤ σ) :
    (1-σ)*p l^2*q l^2*c.flow A l + σ*p l^2*q l^3*c.o ≤
    c.pressure A l + σ*p l^2*q l*A.mean l (fun S => max 0 (c.d-c.sumY S)) := by
  have ind := A.supermodular hl (c.increases hl z) (raw_mono c.i c.a) (raw_mono c.j c.b)
  have b := A.lower hl (f:=fun S => A.mean l (fun T => c.mixed l σ S T))
    (g:=fun S => A.mean l (fun T => c.curve l σ (Y c.i c.a S + Y c.j c.b T)))
    (fun S _ => A.lower hl (fun T _ => h.mix hl z S T))
  have r := b.trans ind
  rw [h.crossed] at r
  change _ ≤ A.mean l (fun S => c.curve l σ (c.sumY S)) at r
  unfold curve at r
  rw [Lin.add,Lin.mul,Lin.mul] at r
  rw [pressure]
  linarith

theorem OK.push (h : c.OK A) {l : ℝ} (hl : 0 ≤ l) :
    p l^2*q l^2*c.flow A l ≤ c.pressure A l := by
  simpa using h.mixed_bound hl (σ:=0) le_rfl

theorem flow_nn (c : Site V) (A : World V ι) {l : ℝ} (hl : 0 ≤ l) : 0 ≤ c.flow A l :=
  add_nonneg (A.nn hl fun _ _ => inactive_nn ..) (A.nn hl fun _ _ => inactive_nn ..)

theorem OK.pressure_nn (h : c.OK A) {l : ℝ} (hl : 0 ≤ l) : 0 ≤ c.pressure A l :=
  (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (flow_nn c A hl)).trans (h.push hl)

theorem OK.mixed_resource (h : c.OK A) {l σ : ℝ} (hl : 0 ≤ l) (z : 0 ≤ σ)
    (r : σ ≤ 1) :
    σ*p l^2*q l^3*c.o ≤
    c.pressure A l + σ*p l^2*q l*A.mean l (fun S => max 0 (c.d-c.sumY S)) :=
  (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg
    (sub_nonneg.mpr r) (sq_nonneg _)) (sq_nonneg _)) (flow_nn c A hl))).trans
      (h.mixed_bound hl z)

@[fun_prop] theorem pressure_cont (c : Site V) (A : World V ι) :
    Continuous (c.pressure A) := by unfold pressure anchor kink;fun_prop
@[fun_prop] theorem op_cont (c : Site V) (A : World V ι) :
    Continuous (c.opening A) := by unfold opening;fun_prop
@[fun_prop] theorem red_cont (c : Site V) (A : World V ι) :
    Continuous (c.innerRed A) := by unfold innerRed;fun_prop

theorem OK.pressure_integral (h : c.OK A) : 0 ≤ Budget.early (c.pressure A) :=
  early_bound (pressure_cont ..) fun _ t => h.pressure_nn t.1.le

end
end DD.Early.Site
