import BOne.ArcOpen

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Arc
open Filter Set Real Gauss

/-! A differential identity for the four overlaps replaces any
case distinction about arcs that contain more than a semicircle. -/
variable {d x y z a b c t R : ℝ}

def portion (d x y t : ℝ) := sector d x y (meeting x y t)
def difference (d x y z t : ℝ) :=
  portion d z x t + portion d x y t - portion d y z t - portion d x x t

theorem portion_cont (d x y : ℝ) : Continuous (portion d x y) := by
  refine (sector_continuous d x y).comp (show Continuous (meeting x y) from ?_)
  unfold meeting gap opening
  fun_prop

theorem portion_void (d x y : ℝ) : portion d x y 0=0 := by
  simp [portion,meeting,gap,opening,sector]

theorem difference_zero (d : ℝ) (ht : 0 < t)
    (hx : |t*x| < 1) (hy : |t*y| < 1) (hz : |t*z| < 1)
    (hp : 0 < x) (h1 : 0 < y+z) (h2 : 0 < z+x) (h3 : 0 < x+y) :
    HasDerivAt (difference d x y z) 0 t := by
  have h := (((meeting_cost d ht hz hx h2).add (meeting_cost d ht hx hy h3)).sub
    (meeting_cost d ht hy hz h1)).sub (meeting_cost d ht hx hx (add_pos hp hp))
  convert! h using 1
  ring

theorem balance (d : ℝ) (ht : 0 < t) (hx : |t*x| < 1) (hy : |t*y| < 1) (hz : |t*z| < 1)
    (hp : 0 < x) (h1 : 0 < y+z) (h2 : 0 < z+x) (h3 : 0 < x+y) :
    difference d x y z t = 0 := by
  have hc : Continuous (difference d x y z) :=
    (((portion_cont d z x).add (portion_cont d x y)).sub (portion_cont d y z)).sub (portion_cont d x x)
  have hd (u : ℝ) (hu : u ∈ Ioo 0 t) : HasDerivAt (difference d x y z) 0 u := by
    have h (p : ℝ) (hh : |t*p| < 1) : |u*p| < 1 := by
      rw [abs_mul,abs_of_pos ht] at hh
      rw [abs_mul,abs_of_pos hu.1]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu.2.le (abs_nonneg p)) hh
    exact difference_zero d hu.1 (h _ hx) (h _ hy) (h _ hz) hp h1 h2 h3
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) ht hc.continuousOn hd
  have h0 : difference d x y z 0=0 := by simp [difference,portion_void]
  rw [sub_zero,h0,sub_zero] at he
  exact (div_eq_zero_iff.mp he.symm).resolve_right ht.ne'

structure Circle (x y z a b c R : ℝ) : Prop where
  pos : 0 < R
  ha : a ∈ Ioo (0:ℝ) (π/2)
  hb : b ∈ Ioo (0:ℝ) π
  hc : c ∈ Ioo (0:ℝ) π
  sum : a+b+c=π
  hx : x=R*cos a
  hy : y=R*cos b
  hz : z=R*cos c

variable (q : Circle x y z a b c R)
include q

theorem Circle.ha' : a ∈ Ioo (0:ℝ) π := ⟨q.ha.1,by linarith only [q.ha.2,pi_pos]⟩
theorem Circle.pivot : 0 < x := by
  rw [q.hx]
  exact mul_pos q.pos (cos_pos_of_mem_Ioo ⟨by linarith only [q.ha.1,pi_pos],q.ha.2⟩)
theorem Circle.yz : 0 < y+z := positive_sum q.hb q.hc q.hy q.hz q.pos
  (by linarith only [q.sum,q.ha.1])
theorem Circle.zx : 0 < z+x := positive_sum q.hc q.ha' q.hz q.hx q.pos
  (by linarith only [q.sum,q.hb.1])
theorem Circle.xy : 0 < x+y := positive_sum q.ha' q.hb q.hx q.hy q.pos
  (by linarith only [q.sum,q.hc.1])

theorem Circle.order (d : ℝ) :
    sector d y z a + sector d z x b + sector d x y c =
      2*sector d y z a + sector d x x (gap a a) := by
  have ht : R⁻¹ ∈ Ioc (0:ℝ) R⁻¹ := ⟨inv_pos.mpr q.pos,le_rfl⟩
  have h := balance d ht.1 (bounded_cut q.pos q.hx q.ha' ht) (bounded_cut q.pos q.hy q.hb ht)
    (bounded_cut q.pos q.hz q.hc ht) q.pivot q.yz q.zx q.xy
  simp only [difference,portion,meeting,opening_at q.pos q.hx q.ha',
    opening_at q.pos q.hy q.hb,opening_at q.pos q.hz q.hc,
    show gap b c=a by unfold gap;linarith only [q.sum],
    show gap c a=b by unfold gap;linarith only [q.sum],
    show gap a b=c by unfold gap;linarith only [q.sum]] at h
  linarith only [h]

end BOne.Arc
