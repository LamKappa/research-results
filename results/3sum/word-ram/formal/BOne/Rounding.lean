import BOne.TrialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite

/-!
§§8,10. Round the number of repetitions to an arbitrary prescribed
multiple, with the same integer inequalities used for choosing the
number of blocks. The multiple and the digit base are fixed before n.
-/
set_option autoImplicit false
namespace BOne.Size
open Seven

def largest (p m s : ℕ) := p^(unit*m*s)
def high (m s : ℕ) := highBits*m*s
def middle (m s : ℕ) := siteBits*m*s
def rest (m s : ℕ) := siteBits*m*s
def level (p m s : ℕ) := 2^(length p m*s)

def blocks (p m stride q n : ℕ) :=
  stride * Nat.clog ((largest p m stride)^q) (n^(q+1))

structure Fits (p m s q n : ℕ) : Prop where
  prime : p.Prime
  width : 1000000000 ≤ digits p
  large : 1000000000 ≤ q
  mpos : 0 < m
  spos : 0 < s
  npos : 1 < n
  lower : n^(q+1) ≤ (largest p m s)^q
  upper : (largest p m s)^q ≤ n^(q+2)

variable {p m s q n a : ℕ}

theorem round (hp : p.Prime) (hd : 1000000000 ≤ digits p) (hq : 1000000000 ≤ q)
    (hm : 0 < m) (ha : 0 < a) (hn : 1 < n) (h : (largest p m a)^q ≤ n) :
    Fits p m (blocks p m a q n) q n := by
  let z := (largest p m a)^q
  let t := Nat.clog z (n^(q+1))
  have hz : 1 < z := Nat.one_lt_pow (by omega)
    (Nat.one_lt_pow (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide : unit ≠ 0) hm.ne') ha.ne') hp.one_lt)
  have hu : 1 < n^(q+1) := Nat.one_lt_pow (by omega) hn
  have ht : 0 < t := Nat.clog_pos hz hu
  have e : (largest p m (a*t))^q = z^t := by
    unfold largest z largest
    rw [←pow_mul,←pow_mul,←pow_mul]
    congr 1;ring
  refine ⟨hp,hd,hq,hm,Nat.mul_pos ha ht,hn,?_,?_⟩
  · change _ ≤ (largest p m (a*t))^q
    rw [e];exact Nat.le_pow_clog hz _
  · change (largest p m (a*t))^q ≤ _
    rw [e]
    have prev : z^t.pred < n^(q+1) := Nat.pow_pred_clog_lt_self hz hu
    calc
      _ = z^t.pred*z := by rw [←pow_succ,show t.pred+1=t from Nat.succ_pred_eq_of_pos ht]
      _ ≤ n^(q+1)*n := Nat.mul_le_mul prev.le h
      _ = _ := (pow_succ _ _).symm

theorem multiple (p m a q n : ℕ) : a ∣ blocks p m a q n := dvd_mul_right _ _

theorem number_exists (B : ℕ) :
    ∃ p, Nat.Prime p ∧ 4*B < p ∧ 1000000000 ≤ digits p := by
  have h (L : ℕ) : ∃ p, Nat.Prime p ∧ 4*B < p ∧ L ≤ digits p := by
    obtain ⟨p,hm,hp⟩ := Nat.exists_infinite_primes (4*B+1+2^L)
    have he : 2^L ≤ 2^digits p := (by omega : 2^L ≤ p).trans (Nat.le_pow_clog (by decide) _)
    exact ⟨p,hp,(Nat.le_add_right (4*B+1) _).trans hm,(Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp he⟩
  exact h _

namespace Fits
variable (h : Fits p m s q n)
include h

theorem pos : 0 < q := by have := h.large;omega
theorem level_gt : 1 < level p m s := Nat.one_lt_pow
  (Nat.mul_pos (length_pos h.prime.one_lt h.mpos) h.spos).ne' (by decide)

theorem digits_range :
    level p m s ^ (unit-1) ≤ largest p m s ∧ largest p m s ≤ level p m s ^ unit := by
  have e := repeated_range (m:=m) (s:=s) (a:=unit) h.prime.one_lt (by decide) (le_trans (by decide) h.width)
  rw [level,←pow_mul,←pow_mul,Nat.mul_comm _ (unit-1),Nat.mul_comm _ unit]
  exact e

theorem big : n ≤ largest p m s := by
  apply (Nat.pow_le_pow_iff_left h.pos.ne').mp
  exact (Nat.pow_le_pow_right (by have := h.npos;omega) (by omega)).trans h.lower

theorem lower_grid : n ≤ level p m s ^ unit := h.big.trans h.digits_range.2

theorem upper_grid : level p m s ^ (unit-2) ≤ n := by
  apply (Nat.pow_le_pow_iff_left (show q+2 ≠ 0 by omega)).mp
  apply le_trans _ ((Nat.pow_le_pow_left h.digits_range.1 q).trans h.upper)
  rw [←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right (Nat.zero_lt_of_lt h.level_gt)
  have := h.large
  unfold unit
  omega

theorem high_small : p^high m s ≤ n := by
  have he := (repeated_range (m:=m) (s:=s) (a:=highBits) h.prime.one_lt (by decide)
    (le_trans (by decide) h.width)).2
  refine he.trans (le_trans ?_ h.upper_grid)
  rw [volume,level,←pow_mul,Nat.mul_comm _ (unit-2)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide : highBits ≤ unit-2))

theorem low_small : p^(middle m s+rest m s) ≤ n := by
  have he := (repeated_range (m:=m) (s:=s) (a:=siteBits+siteBits) h.prime.one_lt (by decide)
    (le_trans (by decide) h.width)).2
  rw [Nat.add_mul,Nat.add_mul] at he
  refine he.trans (le_trans ?_ h.upper_grid)
  rw [volume,level,←pow_mul,Nat.mul_comm _ (unit-2)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide : siteBits+siteBits ≤ unit-2))

end Fits
end BOne.Size
