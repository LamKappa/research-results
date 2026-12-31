import BOne.Seven

/-! All finite rational tests are integer identities. The row of 56
conditional weights is indexed by a family and one relative rotation. -/
set_option autoImplicit false
namespace BOne.Seven
open Finset

def tilt (pos : Bool) : Kind → ℕ :=
  if pos then bySize 10000 6233 3915 2471 else bySize 10000 15251 23428 36444

def num (same pos : Bool) : Kind → ℕ :=
  if same then
    if pos then bySize 13 3 25 25 else bySize 4 3 5 5
  else if pos then bySize 2550373087 98209639240 965035916 20638846234
    else bySize 8100998127 9968897 27662045337 17782767295

def den (same pos : Bool) : Kind → ℕ :=
  if same then
    if pos then bySize 7 1 7 7 else bySize 7 7 14 14
  else if pos then bySize 1104963125 33058728759 256351445 4368582211
    else bySize 17679410000 25301409 82838643496 64430841804

def scale (pos : Bool) : ℕ := if pos then 1 else 16
def weight (pos : Bool) (k : ℕ) := if pos then (2:ℕ)^k else 16/2^k

theorem den_pos (a b : Bool) (i : Kind) : 0 < den a b i := by
  revert a b i;decide +kernel

theorem tilt_pos (b : Bool) (i : Kind) : 0 < tilt b i := by
  revert b i;decide +kernel

theorem same_nat (p : Bool) (i : Kind) :
    (∑ r, weight p (dist i i r)) * den true p i = 7 * scale p * num true p i := by
  revert p i;decide +kernel

set_option maxHeartbeats 4000000 in
theorem changed_nat (p : Bool) (i : Kind) :
    (∑ j, ∑ r, per j * weight p (dist i j r) * tilt p j) * den false p i =
      width * scale p * num false p i * tilt p i := by
  revert p i;decide +kernel

theorem rotated (p : Bool) (a : Pattern) (r : S) :
    ∑ b : Pattern, per b.1 * weight p (cross a b r) * tilt p b.1 =
    ∑ j, ∑ v, per j * weight p (dist a.1 j v) * tilt p j := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  exact Fintype.sum_equiv (Equiv.subLeft (r+a.2)) _ _ fun _ => rfl

theorem same (p : Bool) (a : Pattern) :
    (∑ r, weight p (cross a a r)) * den true p a.1 =
      7 * scale p * num true p a.1 := by
  simpa only [cross,add_sub_cancel_right] using same_nat p a.1

theorem changed (p : Bool) (a : Pattern) (r : S) :
    (∑ b : Pattern, per b.1 * weight p (cross a b r) * tilt p b.1) * den false p a.1 =
      width * scale p * num false p a.1 * tilt p a.1 := by
  rw [rotated]
  exact changed_nat p _

end BOne.Seven
