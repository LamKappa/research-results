import DD.Early.FourWay
import DD.Early.Loan
namespace DD.Early
open Finset KSum Price Clock Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}

theorem no_charge {t : BTree V} (h : A.Region t) {w : ℝ} (hw : 0 ≤ w)
    (z : slack t w = 0) (S : Finset V) : Y t w S = 0 :=
  le_antisymm ((carry_range S h.sorted h.legal hw).2.trans z.le)
    (carry_range S h.sorted h.legal hw).1

theorem alone {t : BTree V} (h : A.Region t) {w d k l D : ℝ}
    (hw : 0 ≤ w) (hl : 0 ≤ l) (z : d ≤ D) :
    p l * kink d k l (slack t w) + p l*A.mean l (inactive t w D) ≤
    A.mean l (fun S => kink d k l (Y t w S)) := by
  have u := hit_law h l
  rw [←show A.mean l (hit t) * kink d k l (slack t w) = p l * kink d k l (slack t w)
      by rw [u],←Lin.times,←Lin.mul,←Lin.add]
  apply A.lower hl
  intro S _
  rcases hit_values t S with e|e
  · rw [low_branch h hw S e,inactive,nohit,e,sub_zero,one_mul,zero_mul,zero_add,usable,kink]
    exact (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (p_pos l).le).trans
      (le_add_of_nonneg_right (mul_nonneg (q_pos hl) (le_max_left ..)))
  · rw [clipped h hw S e,inactive,nohit,e,sub_self,zero_mul,mul_zero,add_zero,one_mul]

namespace Site.OK
variable {c : Site V} (h : c.OK A)
include h

theorem anchorR (r : c.u = 0) (l : ℝ) :
    c.anchor l = p l*kink c.d c.k l c.v' := by
  have nn : 0 ≤ c.d := le_min h.k0 h.z0
  rw [anchor,r,zero_add,kink_zero nn h.k0,zero_add,q];ring

theorem anchorL (r : c.v' = 0) (l : ℝ) :
    c.anchor l = p l*kink c.d c.k l c.u := by
  have nn : 0 ≤ c.d := le_min h.k0 h.z0
  rw [anchor,r,add_zero,kink_zero nn h.k0,add_zero,q];ring

theorem one_on_right (zero : c.u = 0) {D : ℝ} (hd : c.d ≤ D) :
    allot A 1 c.j c.b D ≤ Budget.early (c.pressure A) := by
  apply Budget.compare (share_cont ..) (pressure_cont ..)
  intro l hl
  have ed : (fun S => c.sumY S) = Y c.j c.b := by
    funext S
    change Y c.i c.a S+Y c.j c.b S = _
    rw [no_charge h.part.left h.part.legal.2.1 zero,zero_add]
  rw [share,pow_one,pressure,h.anchorR zero]
  rw [show c.sumY = Y c.j c.b from ed]
  have e := alone (k:=c.k) h.part.right h.part.legal.2.2.2 hl.1.le hd
  have r := mul_le_mul_of_nonneg_left e (sq_nonneg (q l))
  unfold v'
  linarith

theorem one_on_left (zero : c.v' = 0) {D : ℝ} (hd : c.d ≤ D) :
    allot A 1 c.i c.a D ≤ Budget.early (c.pressure A) := by
  apply Budget.compare (share_cont ..) (pressure_cont ..)
  intro l hl
  have ed : c.sumY = Y c.i c.a := by
    funext S
    change Y c.i c.a S+Y c.j c.b S = _
    rw [no_charge h.part.right h.part.legal.2.2.2 zero,add_zero]
  rw [share,pow_one,pressure,h.anchorL zero,ed]
  have e := alone (k:=c.k) h.part.left h.part.legal.2.1 hl.1.le hd
  have r := mul_le_mul_of_nonneg_left e (sq_nonneg (q l))
  unfold u
  linarith

theorem both_share :
    allot A 2 c.i c.a c.di + allot A 2 c.j c.b c.dj ≤ Budget.early (c.pressure A) := by
  rw [allot,allot,←Lin.add]
  refine Budget.compare (by fun_prop) (pressure_cont ..) ?_
  intro l hl
  have e := h.push hl.1.le
  rw [flow,mul_add] at e
  exact e

end Site.OK
end
end DD.Early
