import RP.Receipt.Monotone
namespace Rates
open Relay (Unit mix mixMono mixLeft mixRight mixSelf mixMin mixMax mixExist)
namespace Window

variable {w : Window} {s f x : ℚ} {q : Response} {o : Option Plan}

def atPoint (w : Window) (s f : ℚ) := point s f w.pr w.state

variable (h : w.inBox s f)
include h

theorem inBox.D_le : (w.atPoint s f).D ≤ w.D := by
  unfold atPoint point Window.D
  dsimp only
  split
  · exact le_rfl
  exact omono h.2.1

theorem inBox.e_le (hx : Unit x) :
    w.e x ≤ (w.atPoint s f).e x := by
  have hh := low_mono h.1 h.2.1
  unfold Window.e atPoint point
  dsimp only
  cases w.state
  · exact mul_le_mul_of_nonneg_left hh hx.nn
  · exact hh
  exact le_rfl

theorem inBox.g_le (hx : Unit x) : w.g x ≤ (w.atPoint s f).g x := by
  unfold Window.g atPoint point
  dsimp only
  split
  · exact mixMono hx h.1 (umono h.1)
  exact le_rfl

theorem inBox.credit_le (hx : Unit x) : w.credit x ≤ (w.atPoint s f).credit x := by
  change (if w.state=.openQ then w.g x else offer w.a) ≤
    (if w.state=.openQ then (w.atPoint s f).g x else offer s)
  split
  · exact h.g_le hx
  exact omono h.1

theorem inBox.money_le : w.money ≤ (w.atPoint s f).money := by
  unfold atPoint point Window.money
  dsimp only
  split
  · exact max_le_max le_rfl (sub_le_sub h.1 (mul_le_mul_of_nonneg_left h.2.2.2 ppos.le))
  exact le_rfl

theorem inBox.cash (hx : Unit x) (hr : w.range q) (hb : w.cash x q) :
    (w.atPoint s f).cash x q := by
  have hv := hr.1
  have hl := hr.2.2.1
  have low := sub_le_sub (mul_le_mul_of_nonneg_right h.2.1 hv) (le_refl W)
  refine ⟨?_,(low.trans hb.2.1).trans ?_, (low.trans hb.2.2).trans ?_⟩
  · exact (add_le_add
      (mul_le_mul_of_nonneg_left (max_le_max le_rfl
        (sub_le_sub le_rfl (h.credit_le hx))) Qpos.le)
      (mul_le_mul_of_nonneg_left (max_le_max le_rfl
        (sub_le_sub le_rfl h.money_le)) hl)).trans
        (hb.1.trans (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl h.2.1) hv))
  · exact add_le_add (mul_le_mul_of_nonneg_left (h.g_le hx) Qpos.le)
      (mul_le_mul_of_nonneg_left h.money_le hl)
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (min_le_min le_rfl (h.g_le hx)) Qpos.le))
    (mul_le_mul_of_nonneg_left (min_le_min le_rfl h.money_le) hl)

variable (hr : w.range q)
include hr

theorem inBox.H_le : w.H q ≤ (w.atPoint s f).H q := by
  change w.a-p+(J-w.a)*q.v ≤ s-p+(J-s)*q.v
  linarith only [mul_nonneg (sub_nonneg.mpr hr.2.1) (sub_nonneg.mpr h.1)]

theorem inBox.B_le : w.B q ≤ (w.atPoint s f).B q :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr hr.2.1))
theorem inBox.I_le : w.I q ≤ (w.atPoint s f).I q :=
  min_le_min (h.H_le hr) (h.B_le hr)
theorem inBox.cheap : w.I' q ≤ (w.atPoint s f).I' q :=
  min_le_min (sub_le_sub (h.H_le hr)
      (mul_le_mul_of_nonneg_left (sub_le_sub h.2.1 le_rfl) ωpos.le))
    (sub_le_sub (h.B_le hr) (mul_le_mul_of_nonneg_left h.2.1 ωpos.le))

end Window
end Rates
