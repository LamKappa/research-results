import DD.Early.Lift
import DD.Budget.Dawn
/-! A child's residual credit buys the replacement of its conditional
right-hand side. The entire transfer is defined before any choice of
parent thresholds. -/
namespace DD.Early
open Budget Price Clock KSum Finset
noncomputable section
variable {V ι : Type} [DecidableEq V] (A : World V ι)

def red (i : V) (F : Finset V → ℝ) (l : ℝ) :=
  q l^2*(q l*A.mean l F - A.mean l (fun S => (1-missed i S)*F S))

def share (n : ℕ) (t : BTree V) (w d : ℝ) (l : ℝ) :=
   p l^n*q l^2*A.mean l (inactive t w d)
def allot (n : ℕ) (t : BTree V) (w d : ℝ) :=
  Budget.early (share A n t w d)

variable {A}

theorem red_sub (A : World V ι) (i : V) (f g : Finset V → ℝ) (l : ℝ) :
    red A i (fun S => f S-g S) l = red A i f l-red A i g l := by
  simp only [red,mul_sub,Lin.sub];ring

theorem red_pos {i : V} (hi : i ∈ A.U) {f : Finset V → ℝ} (k : Monotone f)
    {l : ℝ} (hl : 0 ≤ l) : 0 ≤ red A i f l := by
  have co := A.positive_joint hl (missed_mono i) k
  rw [missPrice _ hi] at co
  rw [red,q]
  apply mul_nonneg (sq_nonneg _)
  simp only [sub_mul,one_mul,Lin.sub];linarith

theorem red_split {i : V} (hi : i ∈ A.U) {f g : Finset V → ℝ}
    (k : Monotone (fun S => f S-g S)) {l : ℝ} (hl : 0 ≤ l) :
    red A i g l ≤ red A i f l :=
  sub_nonneg.mp ((red_sub A i f g l) ▸ red_pos hi k hl)

@[fun_prop] theorem red_cont (A : World V ι) (i : V) (f) : Continuous (red A i f) := by
  unfold red;fun_prop
@[fun_prop] theorem share_cont (A : World V ι) (n : ℕ) (t) (w d) :
    Continuous (share A n t w d) := by unfold share;fun_prop

theorem share_nn (A : World V ι) (n : ℕ) (t) (w d) {l : ℝ} (hl : 0 ≤ l) :
    0 ≤ share A n t w d l :=
  mul_nonneg (mul_nonneg (pow_nonneg (p_pos _).le n) (sq_nonneg _))
    (A.nn hl (fun _ _ => inactive_nn ..))

theorem allot_nn (A : World V ι) (n : ℕ) (t) (w d) :
    0 ≤ allot A n t w d := early_bound (share_cont ..) fun _ ht => share_nn _ _ _ _ _ ht.1.le

namespace Site
variable (c : Site V)
def crop (A : World V ι) (d : ℝ) :=
  red A c.second (usable c.tree c.w d)
def stake (A : World V ι) (n : ℕ) (d : ℝ) (l : ℝ) := p l^n*c.crop A d l
def tender (A : World V ι) (n : ℕ) (d : ℝ) := Budget.early (c.stake A n d)

@[fun_prop] theorem stake_cont (A : World V ι) (n : ℕ) (d : ℝ) :
    Continuous (c.stake A n d) := by unfold stake crop;fun_prop

theorem clear_transfer (A : World V ι) (n : ℕ) (d l : ℝ) :
    share A n c.tree c.w d l + c.stake A n d l =
      p l^n * q l^3 * A.mean l (usable c.tree c.w d) := by
  let f := usable c.tree c.w d
  change p l^n*q l^2*A.mean l (fun S => (1-missed c.second S)*f S) +
      p l^n*red A c.second f l = p l^n*q l^3*A.mean l f
  rw [red];ring

variable {c}
namespace OK
variable (h : c.OK A)
include h
theorem crop_nn (d : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    0 ≤ c.crop A d l :=
  red_pos h.part.right.rep (clip_mono c.tree c.w d) hl

theorem dividend_nonneg {l : ℝ} (hl : 0 ≤ l) : 0 ≤ c.innerRed A l :=
  red_pos h.part.right.rep c.afterMono hl

theorem crop_le (d : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    c.crop A d l ≤ c.innerRed A l := by
  change red A c.second _ _ ≤ red A c.second c.after _
  apply red_split h.part.right.rep _ hl
  intro S T le
  change c.after S - max 0 (c.after S-d) ≤ c.after T-max 0 (c.after T-d)
  have eq (a : ℝ) : a-max 0 (a-d) = min d a := by rw [slack_diff];ring
  rw [eq,eq]
  exact min_le_min le_rfl (c.afterMono le)

theorem stake_bounds (d : ℝ) (n : ℕ) {l} (hl : 0 ≤ l) :
    0 ≤ c.stake A n d l ∧ c.stake A n d l ≤ c.innerRed A l := by
  have z := h.crop_nn d hl
  exact ⟨mul_nonneg (pow_nonneg (p_pos _).le _) z,
    (mul_le_of_le_one_left z (pow_le_one₀ (p_pos _).le (p_le hl))).trans (h.crop_le d hl)⟩

theorem loan (d : ℝ) (n : ℕ) :
    areaValue n 3*(c.V'-d) + areaValue (n+1) 3*(c.U-c.V') ≤
    allot A n c.tree c.w d + c.tender A n d := by
  rw [allot,tender,←Lin.add,←(sums n 3).1,←(sums (n+1) 3).1,←Lin.times,←Lin.times,
    ←Lin.add]
  refine Budget.compare (by fun_prop) (by fun_prop) ?_
  intro l hl
  rw [c.clear_transfer]
  have m := mul_le_mul_of_nonneg_left (h.lift d hl.1.le)
    (mul_nonneg (pow_nonneg (p_pos l).le n) (pow_nonneg (q_pos hl.1.le) 3))
  refine le_trans (le_of_eq ?_) m
  rw [density,density,pow_succ,pow_succ _ (n+1),pow_succ _ n];ring

theorem loan2 (d : ℝ) :
    E₂*c.V'+E₃*(c.U-c.V') - E₂*d ≤ allot A 2 c.tree c.w d + c.tender A 2 d := by
  have m := h.loan d 2
  norm_num only [show (2+1:ℕ) = 3 from rfl] at m
  rw [← (sums 2 3).1,← (sums 3 3).1,bill2,bill3] at m
  linarith

theorem loan1 (d : ℝ) :
    E*max 0 (c.V'-d) ≤ allot A 1 c.tree c.w d + c.tender A 1 d := by
  have m := h.loan d 1
  norm_num only [show (1+1:ℕ) = 2 from rfl] at m
  rw [←(sums 1 3).1,←(sums 2 3).1,bill1,bill2] at m
  have z := (Price.early.1.trans Price.early.2.1).le
  have t := mul_nonneg z (sub_nonneg.mpr c.VleU)
  rcases max_choice 0 (c.V'-d) with e|e
  · rw [e,mul_zero]
    exact add_nonneg (allot_nn ..)
      (early_bound (c.stake_cont ..) fun _ ht => (h.stake_bounds d 1 ht.1.le).1)
  · rw [e];linarith
end OK
end Site
end
end DD.Early
