import Candidate.Offline2087.Marginal

namespace Offline2087.Offer
open OnlineRTSP OnlineRTSP.Network
open Tail (a d t₀ A)

structure Slot where
  /-- Distinct labels remain distinct at coincident clocks, including zero-price labels. -/
  number : Nat
  tag : Nat
  clock : Rat
  amount : Rat
  deriving DecidableEq

/-- The two outer segments. This is an antiderivative measured from the right. -/
def ramp (b x : Rat) := max (b-x) 0
def area (b x : Rat) := ramp b x * ramp b x / 2
def remained (x : Rat) := area t₀ x + area a x - area d x
def outside (x : Rat) := max (t₀-x) 0 + max (a - max d x) 0

theorem ramp_diff (b x r : Rat) (p : 0 ≤ r) :
    0 ≤ ramp b x - ramp b (x+r) ∧ ramp b x-ramp b (x+r) ≤ r := by unfold ramp;grind

theorem area_step (b x r : Rat) (p : 0 ≤ r) :
    area b x-area b (x+r) ≤ r*ramp b x := by
  obtain ⟨u,v⟩ := ramp_diff b x r p
  have a : 0 ≤ ramp b x := by unfold ramp;grind
  have l := Rat.mul_le_mul_of_nonneg_right v a
  have z := Tail.nonneg_sq (ramp b x-ramp b (x+r))
  unfold area;grind

theorem outer_step (a d x r : Rat) (p : 0 ≤ r) (u : d ≤ a) :
    area a x-area d x-(area a (x+r)-area d (x+r)) ≤ r*max (a-max d x) 0 := by
  by_cases l : d ≤ x
  · have v := area_step a x r p
    rw [show max d x = x by grind,show area d x=0 by
      unfold area;rw [show ramp d x=0 by unfold ramp;grind];grind,
      show area d (x+r)=0 by unfold area;rw [show ramp d (x+r)=0 by unfold ramp;grind];grind]
    unfold ramp at v;grind
  · have l₀ : ramp a x = a-x := by unfold ramp;grind
    have l₁ : ramp d x = d-x := by unfold ramp;grind
    rw [show max (a-max d x) 0 = a-d by grind]
    unfold area
    rw [l₀,l₁]
    by_cases b : x+r ≤ d
    · rw [show ramp a (x+r) = a-(x+r) by unfold ramp;grind,
        show ramp d (x+r) = d-(x+r) by unfold ramp;grind]
      grind
    · rw [show ramp d (x+r) = 0 by unfold ramp;grind]
      by_cases e : x+r ≤ a
      · rw [show ramp a (x+r)=a-(x+r) by unfold ramp;grind]
        have := Tail.nonneg_sq (x+r-d);grind
      · rw [show ramp a (x+r)=0 by unfold ramp;grind]
        have := Rat.mul_nonneg (show 0 ≤ a-d by grind) (show 0 ≤ 2*(x+r)-a-d by grind)
        grind

theorem outside_bound (x r : Rat) (p : 0 ≤ r) :
    remained x-remained (x+r) ≤ r*outside x := by
  have u := outer_step a d x r p (by decide +kernel)
  have l := area_step t₀ x r p
  rw [ramp] at l
  unfold remained outside
  grind

def covers (x : Rat) : List Slot → Prop
  | [] => x = 1
  | u::l => x=u.clock ∧ 0 ≤ u.amount ∧ covers (x+u.amount) l

theorem whole (x : Rat) (l : List Slot) (h : covers x l) :
    x+sumOn l Slot.amount=1 ∧ remained x ≤ sumOn l (fun u => u.amount*outside u.clock) := by
  induction l generalizing x with
  | nil =>
    change x=1 at h
    subst x
    exact ⟨Rat.add_zero _,show remained 1 ≤ 0 by decide +kernel⟩
  | cons u l ih =>
    obtain ⟨rfl,p,a⟩ := h
    obtain ⟨eq,charge⟩ := ih _ a
    have := outside_bound u.clock u.amount p
    change _+(u.amount+sumOn l _) = 1 ∧ _ ≤ u.amount*outside u.clock+sumOn l _
    grind

theorem basic_fee (l : List Slot) (h : Rat) (ok : covers 0 l) (hp : 0<h) :
    sumOn l (fun u => u.amount*basic u.tag h u.clock) ≤ 1-A/h := by
  obtain ⟨eq,charge⟩ := whole 0 l ok
  have c : remained 0=A := by decide +kernel
  rw [c] at charge
  have e (u : Slot) : u.amount*basic u.tag h u.clock =
      u.amount + (u.amount*outside u.clock)*(-(1/h)) := by unfold basic outside;grind
  rw [sumOn_congr _ (fun u _ => e u),sumOn_add,sum_scale]
  have p : 0 ≤ 1/h := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt hp)];decide
  have t := Rat.mul_le_mul_of_nonneg_right charge p
  grind

end Offline2087.Offer
