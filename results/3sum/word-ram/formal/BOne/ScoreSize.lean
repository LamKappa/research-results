import BOne.ScoreChecked
import BOne.ActualBound
import BOne.Tiling

/-! Explicit front block sizes and a prefix cut realizable by taking
a fixed multiple of the repetition count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open scoped Classical
namespace BOne.Seven
open Word3.Transform BOne.Flag
variable {p m J b : ℕ} [Fact p.Prime]

abbrev AxisF (p m : ℕ) :=
  (Fin (siteBits*m) → Fin (Word3.Transform.width p)) ×
  (Fin (colorBits*m) → Fin (Word3.Transform.width p))
abbrev ScoreRow (p m : ℕ) := Score.Row (H p m) (AxisF p m)
def kernelForScore (p m : ℕ) [Fact p.Prime] : Kernel (E p m × U p m) (AxisF p m) (·+·) :=
  ((primeAxis p).power (Fin (siteBits*m))).pair ((primeAxis p).power (Fin (colorBits*m)))

abbrev colBits := 326916242
abbrev scoreBits := 381025471
abbrev takeBits := 42000000
abbrev leaveBits := 339025471

theorem axis_size (hp : 400000000 ≤ digits p) (m : ℕ) :
    Fintype.card (AxisF p m) ≤ volume (siteBits+colorBits+1) (length p m) := by
  simp only [AxisF,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_add,←Nat.add_mul]
  have h : siteBits+colorBits ≤ digits p := le_trans (by decide) hp
  have hu := (Word3.Transform.width_lt p).2
  apply (Nat.pow_le_pow_left hu.le _).trans
  rw [mul_pow,mul_comm]
  have e : 2^((siteBits+colorBits)*m) ≤ volume 1 (length p m) := by
    rw [volume,one_mul,length,Nat.mul_comm m]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m h)
  exact mul_bound (digit_range (Fact.out : p.Prime).one_lt (by decide) h).2 e

theorem score_size (hp : 400000000 ≤ digits p) (m : ℕ) :
    Fintype.card (ScoreRow p m) ≤ volume scoreBits (length p m) := by
  have h : highBits ≤ digits p := le_trans (by decide) hp
  have he : Fintype.card (H p m) ≤ volume highBits (length p m) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact (digit_range (Fact.out : p.Prime).one_lt (by decide) h).2
  rw [Fintype.card_prod,Fintype.card_prod]
  have hr := mul_bound (mul_bound he he) (axis_size hp m)
  exact hr

namespace Certificate
variable (B : Certificate p m J b)

theorem column_size (hp : 400000000 ≤ digits p) :
    Fintype.card (Score.Column B.L) ≤ volume colBits (length p m) := by
  let k := length p m
  have hk : 3 ≤ k := by have := B.posJ;have := B.slack.large;unfold k;omega
  have hg : Fintype.card (Space J k) ≤ volume (shiftBits+1) k :=
    (space_range B.posJ B.slack.large).2
  have ht : Fintype.card (Tags p m) ≤ volume (tagBits+1) k :=
    (tag_range (Fact.out : p.Prime).one_lt (le_trans (by decide) hp) m).2.trans
      (Nat.pow_le_pow_right (by decide)
        (show tagBits*k+3 ≤ (tagBits+1)*k by rw [Nat.add_mul];omega))
  have hi : (2:ℕ)^(Fintype.card (Bits k)-highBits*k) ≤ volume rowBits k := by
    rw [bit_count,volume]
    exact Nat.pow_le_pow_right (by decide) (by unfold bits highBits rowBits;omega)
  unfold Score.Column
  rw [Fintype.card_prod,Layout.row_bound B.masks]
  have h := mul_bound hg (mul_bound ht hi)
  exact h

def scoreData := Score.Fixed B.book (kernelForScore p m)

theorem exists_scorer : Nonempty B.scoreData := Score.fixed B.book _

end Certificate

theorem split_powers (k t : ℕ) :
    volume scoreBits k ^ (takeBits*t) = volume takeBits (k*(scoreBits*t)) ∧
    volume scoreBits k ^ (leaveBits*t) = volume leaveBits (k*(scoreBits*t)) ∧
    takeBits*t + leaveBits*t = scoreBits*t := by
  unfold volume
  constructor
  · rw [←pow_mul];congr 1;ring
  constructor
  · rw [←pow_mul];congr 1;ring
  · rw [←Nat.add_mul];rfl

theorem front_budget {A R k : ℕ} (hA : A ≤ volume colBits k) (hR : R ≤ volume scoreBits k)
    (t : ℕ) :
    let s := scoreBits*t
    let K := k*s
    let batches := R^(takeBits*t)
    let suffixSize := volume scoreBits k ^ (leaveBits*t)
    A^s ≤ volume memBits K ∧ suffixSize ≤ volume memBits K ∧
      batches*A^s ≤ volume timeBits K ∧ batches*suffixSize ≤ volume timeBits K ∧
      R^s ≤ volume timeBits K := by
  intro s K batches suffixSize
  obtain ⟨a,c,_⟩ := split_powers k t
  have h : A^s ≤ volume colBits K := (Nat.pow_le_pow_left hA s).trans_eq (volume_pow ..)
  have q : batches ≤ volume takeBits K := (Nat.pow_le_pow_left hR _).trans_eq a
  have z : suffixSize ≤ volume leaveBits K := c.le
  exact ⟨h.trans (volume_mono _ (by decide)),z.trans (volume_mono _ (by decide)),
    (mul_bound q h).trans (volume_mono _ (by decide)),(mul_bound q z).trans (volume_mono _ (by decide)),
    ((Nat.pow_le_pow_left hR s).trans_eq (volume_pow ..)).trans (volume_mono _ (by decide))⟩

end BOne.Seven
