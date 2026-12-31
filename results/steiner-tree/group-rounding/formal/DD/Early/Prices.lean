import DD.Early.Cash
import DD.Budget.Super
/-! Exact analytic decomposition of the early local bill. -/
namespace DD.Early
open KSum Finset Twig Budget Clock Price
noncomputable section
variable {V ι : Type}

def kink (d k l u : ℝ) := p l*max 0 (u-d)+q l*max 0 (u-k)
theorem curved (d k : ℝ) {l : ℝ} (h : 0 ≤ l) : IncreasingDifferences (kink d k l) :=
  ((IncreasingDifferences.excess d).times (p_pos _).le).plus
    ((IncreasingDifferences.excess k).times (q_pos h))
theorem kink_zero {d k : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k) (l : ℝ) : kink d k l 0 = 0 := by
  rw [kink,max_eq_left (by linarith : 0-d ≤ 0),max_eq_left (by linarith : 0-k ≤ 0)]
  ring

namespace Site
variable (c : Site V)

def anchor (l : ℝ) :=
  (p l)^2 * kink c.d c.k l (c.u+c.v') +
  p l*q l * (kink c.d c.k l c.u + kink c.d c.k l c.v')

def nominalCash (l : ℝ) := p l*(1+q l)*c.z - p l*(q l)^3*c.g +
  (p l)^2*(q l)^2*(c.u+c.v') - (q l)^2*c.anchor l +
  p l*(1+(q l)^3)*(c.w-c.z)

def leak := max 0 (c.u-c.k) + max 0 (c.v'-c.k)
def shared := c.U-max 0 (min c.k c.u-c.z)-max 0 (min c.k c.v'-c.z)

def price0 : ℝ := Price.B*c.z + (h+Price.L)*(c.w-c.z) - Price.L*c.g -
  Price.tau*max 0 (c.z-c.k) - Price.L*c.leak + Price.E*c.shared

theorem slack_diff (w d : ℝ) : max 0 (w-d) = w - min d w := by
  rcases le_total w d with r|r
  · rw [min_eq_right r,max_eq_left (sub_nonpos.mpr r),sub_self]
  · rw [min_eq_left r,max_eq_right (sub_nonneg.mpr r)]

theorem kink_id (l w : ℝ) :
    kink c.d c.k l w = w - p l * min c.d w - q l * min c.k w := by
  rw [kink,slack_diff,slack_diff,q];ring

theorem auxiliary (w : ℝ) :
    max 0 (min c.k w-c.z) = min c.k w - min c.d w := by
  rw [slack_diff,d,←min_assoc,min_comm c.z]

theorem shared_eq :
    c.shared = c.k-c.d - (min c.k c.u - min c.d c.u) - (min c.k c.v' - min c.d c.v') := by
  rw [shared,c.auxiliary,c.auxiliary,U,slack_diff,min_comm c.z c.k];rfl

theorem daily (l : ℝ) :
    c.nominalCash l =
      (p l + density 0 1 l + density 1 2 l)*c.z +
      (p l+density 0 3 l)*(c.w-c.z) - density 0 3 l*c.g -
      density 1 2 l * max 0 (c.z-c.k) - density 0 3 l*c.leak +
      density 1 3 l*c.shared := by
  have k : c.k ≤ c.u+c.v' := (min_le_right ..).trans (min_le_left ..)
  have d : c.d ≤ c.u+c.v' := (min_le_left ..).trans k
  rw [nominalCash,anchor,c.kink_id,c.kink_id,c.kink_id,min_eq_left k,min_eq_left d,
      c.shared_eq,leak,slack_diff,slack_diff,slack_diff]
  unfold Site.d density q
  norm_num
  ring

theorem nominal_cost : Budget.early c.nominalCash = c.price0 := by
  rw [show c.nominalCash = _ from funext c.daily]
  simp only [Lin.add,Lin.times,Lin.sub,early_plain,book1,book3,book4,bill1]
  unfold price0 Price.B
  ring

variable [DecidableEq V]
def opening (A : World V ι) (l : ℝ) :=
    A.mean l (fun S => c.both S * c.openDrop S) - (q l)^2*A.mean l c.openDrop
def innerRed (A : World V ι) (l : ℝ) :=
    (q l)^2 * (q l*A.mean l c.after -
    A.mean l (fun S => (1-missed c.second S)*c.after S))
def pressure (A : World V ι) (l : ℝ) :=
    (q l)^2*(A.mean l (fun S => kink c.d c.k l (c.sumY S)) - c.anchor l)

variable {c} {A : World V ι}

theorem OK.spent (h : c.OK A) (l : ℝ) :
    A.mean l c.spendAt = c.z - A.mean l (fun S => c.both S*c.openDrop S) +
      (c.w-c.z)*p l := by
  have e := missPrice A (i:=c.first) h.part.left.rep l
  rw [show c.spendAt = _ from funext c.open_spend,Lin.add,Lin.sub,A.const,Lin.mul,e]

theorem OK.afterCost (h : c.OK A) (l : ℝ) :
    wsum A c.tree c.w l = p l*c.rho +
      A.mean l (fun S => (1-missed c.second S)*c.after S) := by
  rw [wsum,show (fun S => (quote S c.tree c.w).carry) = _ from funext h.remainder,Lin.add,
      Lin.times,missPrice A (i:=c.second) h.part.right.rep]

end Site
end
end DD.Early
