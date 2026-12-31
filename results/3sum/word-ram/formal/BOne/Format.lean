import BOne.Layer
import BOne.RankExtract

/-! The rectangular rank step. This file makes the open inequality
visible as a proposition about the specific rational tensor. The
inequality remains an open premise. All other transformations here
include the simultaneous layer tags on the longer side. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
open scoped Classical
namespace BOne.Seven
open OAI.LinearAlgebra.SpectralBooks Word3

def radius : ℝ :=
  2 * (shortBits:ℝ)^2 / Real.sqrt (4*(shortBits:ℝ)^2-(longBits:ℝ)^2)

theorem strict_radius : radius < rankBits := by
  have h : 0 < 4*(shortBits:ℝ)^2-(longBits:ℝ)^2 := by norm_num [shortBits,longBits]
  have w : (2*(shortBits:ℝ)^2)^2 <
      (rankBits:ℝ)^2 * (4*(shortBits:ℝ)^2-(longBits:ℝ)^2) := by
    norm_num [shortBits,rankBits,longBits]
  rw [radius,div_lt_iff₀ (Real.sqrt_pos.mpr h)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  conv_rhs => rw [mul_pow,Real.sq_sqrt h.le]
  exact w

theorem region :
    shortBits ≤ longBits ∧ longBits^2 < 2*shortBits^2 ∧ longBits < rankBits := by decide

theorem margin {k : ℕ} (hk : 0 < k) :
    ((2:ℝ)^k) ^ radius < (volume rankBits k:ℝ) := by
  have hp : 1 < (2:ℝ)^k := one_lt_pow₀ (by norm_num) hk.ne'
  apply (Real.rpow_lt_rpow_of_exponent_lt hp strict_radius).trans_eq
  rw [Real.rpow_natCast,volume,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,mul_comm k]

namespace Certificate
variable {p m J b : ℕ} [Fact p.Prime] (B : Certificate p m J b)

def combine (x y : Ax (H p m) (E p m) (U p m)) : Pt (H p m) (E p m) (U p m) :=
  (x+y,y.1.1)

def array (x : Inputs p m J) (o : B.Outputs) (y : Inputs p m J) : ℚ :=
  (Round.array B.book.encoding.names B.g combine x o y : ℚ)

abbrev radix (p m J : ℕ) := volume rankBits (length p m*J)

/-- This is the only rank hypothesis needed by the integer table extractor.
ACMV 2612.05793v1 Theorem 1.2 would suffice, in the second branch
of that theorem. This comment gives no formal proof of the hypothesis. -/
def Rectangular : Prop :=
  asymptoticRank B.array ≤ ((2:ℝ)^(length p m*J)) ^ radius

theorem dimensions (hj : 155887202 ≤ J) :
    Fintype.card (Inputs p m J) ≤ volume shortBits (length p m*J) ∧
    Fintype.card B.Outputs ≤ volume longBits (length p m*J) :=
  ⟨input_bound,B.capacity hj⟩

theorem strict_rank (h : B.Rectangular) :
    asymptoticRank B.array < (radix p m J:ℝ) :=
  lt_of_le_of_lt h (margin (Nat.mul_pos (by have := B.slack.large;have := B.posJ;omega) B.posJ))

theorem fixed (hj : 155887202 ≤ J)
    (h : asymptoticRank B.array < (radix p m J:ℝ)) :
    ∃ r : ℕ, 0 < r ∧
    ∃ F : IntegerTable.Square (Fin r → Inputs p m J) (Fin r → B.Outputs)
      (Fin r → Inputs p m J) ((radix p m J)^r), F.Valid (Table.lift B.array) := by
  have inSize : Fintype.card (Inputs p m J) ≤ radix p m J :=
    input_bound.trans (volume_mono _ (by decide))
  have outSize : Fintype.card B.Outputs ≤ radix p m J :=
    (B.capacity hj).trans (volume_mono _ (by decide))
  exact BOne.Rank.integer_square h inSize outSize inSize

end Certificate
end BOne.Seven
