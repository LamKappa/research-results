import BOne.TrialFull
import BOne.AlignSize

/-! Simultaneous cost of all subprograms of one front X test.
The score is paid at the cost of a full rectangular output in time
and a suffix in space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Emitter
open Word3 Word3.Ram Seven BOne.Size BOne.Arrays
variable {p m : ℕ} [hp : Fact p.Prime] {X Y : Type} {B : Context X} {G : Context Y}
    {π : Y → X} {s : X → ℕ} {D : (x : X) → Seven.Data p m (s x)}
    {P : (x : X) → Certificate.Dye p m (s x)}
open BOne.Screen BOne.Flag
variable {J b : ℕ} (T : Certificate p m J b)
    {t : X → ℕ}

theorem source_rate (big : 400000000 ≤ digits p) (s : X → ℕ) (x : X) :
    sourceTime p m s x ≤ level p m (s x)^memBits := by
  have h : highBits ≤ digits p := le_trans (by decide) big
  have hi : Highs p m ≤ volume highBits (Seven.length p m) := by
    simp only [Highs,H,Binary.Dg,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact (digit_range hp.out.one_lt (by decide) h).2
  unfold sourceTime span scoreWidth
  rw [←mul_pow]
  apply (Nat.pow_le_pow_left (mul_bound hi (axis_size big m)) _).trans
  rw [volume_pow,←Plan.budget_eq]
  exact volume_mono _ (by decide)

theorem price (big : 400000000 ≤ digits p) {a c : X → ℕ} (x : X) (u : ℕ)
    (ha : a x = takeBits*u) (hc : c x = leaveBits*u)
    (large : 100 ≤ level p m (a x+c x)) :
    1+batchWords p m a c x ≤ level p m (a x+c x)^(memBits+1) ∧
    batchTicks T a c x+1 ≤ level p m (a x+c x)^(timeBits+1) := by
  let s := fun i => a i + c i
  let z := level p m (s x)
  have p₀ : 0 < z := lt_of_lt_of_le (by decide : 0 < 100) large
  have cap := front_budget (T.column_size big) (score_size big m) u
  have site : s x = scoreBits*u := by
    dsimp only [s];rw [ha,hc];exact (split_powers 0 u).2.2
  have bck : rangeScore p m ^ c x ≤ z^memBits :=
    by rw [hc,show z = level p m (scoreBits*u) from congrArg (level p m) site]
       exact cap.2.1.trans_eq (Plan.budget_eq p m _ memBits)
  have use₀ : sourceTime p m s x ≤ z^memBits := source_rate big s x
  have use₁ : sourceTime p m s x ≤ z^timeBits :=
    use₀.trans (Nat.pow_le_pow_right p₀ (by decide : memBits ≤ timeBits))
  have dot : Tile.price (Score.Column T.L) (ScoreRow p m) (rangeScore p m) a c x ≤
      z^timeBits+z^timeBits := by
    unfold Tile.price
    rw [Nat.mul_add,ha,hc,(split_powers 0 u).2.2,
      show z = level p m (scoreBits*u) from congrArg (level p m) site,←Plan.budget_eq]
    exact Nat.add_le_add cap.2.2.1 cap.2.2.2.1
  have hz : 100 ≤ z := large
  constructor
  · have h : 0 < z^memBits := Nat.pow_pos p₀
    change 1+(7*rangeScore p m^c x+4*sourceTime p m s x+4*sourceTime p m s x) ≤ z^(memBits+1)
    apply le_trans _ ((Nat.mul_le_mul_right (z^memBits) hz).trans_eq (pow_succ' ..).symm)
    omega
  · have h : 0 < z^timeBits := Nat.pow_pos p₀
    change sourceTime p m s x+(sourceTime p m s x+
      Tile.price (Score.Column T.L) (ScoreRow p m) (rangeScore p m) a c x)+1 ≤ z^(timeBits+1)
    apply le_trans _ ((Nat.mul_le_mul_right (z^timeBits) hz).trans_eq (pow_succ' ..).symm)
    omega

end BOne.Emitter
