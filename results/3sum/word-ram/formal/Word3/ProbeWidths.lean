import Word3.ProbeSizes

/-! The concrete key radix and the peak size of both sparse directories.
No materialization of the pair stream is included in the layout. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
namespace Word3.Probe.Axes
open Orbit Orbit.Shifts

variable {p m a z : ℕ}

open Phys

abbrev Physical (p m a : ℕ) (α : Type) (v : ℕ) :=
  Lanes α (Direct p (directRows p m a)) (Full p (25*m) a) (BandAll p (25*m) a) (Rank.Dig p v)

def rightAt (p m a : ℕ) [NeZero p] := rightCode p (directRows p m a) (25*m) a
def leftAt (p m a v : ℕ) [NeZero p] := leftCode p (directRows p m a) (25*m) a v

theorem Grid.free_width (h : Grid p m a z) :
    2^(313664*(25*m)*Fintype.card (Fin a)) = z^7841600 := by
  rw [Fintype.card_fin,h.root,←pow_mul]
  congr 1
  ring

theorem Grid.width_from_radix (h : Grid p m a z) {V : Type} (c : Codec V) {n : ℕ}
    (hc : c.radix ≤ z^n) : c.width ≤ m*a*n := by
  rw [h.root,←pow_mul] at hc
  exact Nat.clog_le_of_le_pow hc

variable [NeZero p]

theorem Grid.widthRight (h : Grid p m a z) :
    (rightAt p m a).width ≤ m*a*22026403 := by
  apply h.width_from_radix
  rw [rightAt,right_radix]
  have he : ((2^4)^(192632*(25*m)))^a = z^19263200 := by
    rw [h.root,←pow_mul,←pow_mul,←pow_mul]
    congr 1
    ring
  rw [he]
  have hu := times h.direct_range.2 (times (one h.large) (times (one h.large)
    (le_refl (z^19263200))))
  rw [show 2763201+(1+(1+19263200)) = 22026403 by decide] at hu
  exact hu

theorem Grid.widthLeft (h : Grid p m a z) {v : ℕ} (hv : v ≤ tailRows p m a) :
    (leftAt p m a v).width ≤ m*a*21395206 := by
  apply h.width_from_radix
  rw [leftAt,left_radix,pow_add p (highRows p m a + lowRows p m a)]
  have ht := (Nat.pow_le_pow_right (NeZero.pos p) hv).trans h.dimensions.2.2.2.2.2
  have hu := times h.prefix_range.2 ht
  rw [show 15168005+(Scale.Y+1) = 21395206 by decide] at hu
  exact hu

theorem Grid.width (h : Grid p m a z) {v : ℕ} (hv : v ≤ tailRows p m a) :
    widthWork (rightAt p m a).width (leftAt p m a v).width ≤ z^3 := by
  have hr := h.widthRight
  have hl := h.widthLeft hv
  have hm := h.floor_size
  have h8 : 8 ≤ z := by have := h.zbig;omega
  have he : widthWork (rightAt p m a).width (leftAt p m a v).width ≤ 200000000 * z := by
    unfold widthWork
    omega
  have h2 : 200000000 ≤ z^2 := by
    rw [sq]
    exact Nat.mul_le_mul h.large h.zbig
  rw [pow_succ z 2]
  exact he.trans (Nat.mul_le_mul_right _ h2)

variable {α : Type} {v : ℕ}

structure Lengths (L : Physical p m a α v) (z : ℕ) : Prop where
  left : L.left.card ≤ z^Scale.reserve
  right : L.right.card ≤ z^Scale.reserve
  target : L.target.card ≤ z^Scale.reserve

omit [NeZero p] in
theorem Grid.empty (h : Grid p m a z) (L : Physical p m a α v) (hn : Lengths L z) :
    emptyWork L ≤ z^18763201 := by
  have h1 := increase h.large (relax h.pos (one h.large) (by decide : 1 ≤ Scale.reserve)) hn.right
  have h2 := times hn.target h.ell_pow
  have he := increase h.large
    (relax h.pos h1 (by decide : Scale.reserve+1 ≤ Scale.reserve+2763201)) h2
  rw [show Scale.reserve+2763201+1 = 18763201 by decide] at he
  exact he

theorem Grid.peak_width (h : Grid p m a z) (L : Physical p m a α v)
    (hv : v ≤ tailRows p m a) (hn : Lengths L z) :
    widthWork (rightAt p m a).width (leftAt p m a v).width *
      (2 + L.right.card + L.left.card * 2^(ell p (directRows p m a) +
        313664*(25*m)*Fintype.card (Fin a))) ≤ z^26604804 := by
  rw [pow_add,h.free_width]
  have h1 := increase h.large (relax h.pos (one h.large) (by decide : 1 ≤ Scale.reserve)) hn.right
  have h2 := times hn.left (times h.ell_pow (le_refl (z^7841600)))
  have he := times (h.width hv) (increase h.large
    (relax h.pos h1 (by decide : Scale.reserve+1 ≤ Scale.reserve+(2763201+7841600))) h2)
  rw [show 3+(Scale.reserve+(2763201+7841600)+1) = 26604804 by decide] at he
  exact he

end Word3.Probe.Axes
