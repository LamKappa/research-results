import BOne.GridSource
import BOne.Rates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.GridLemma
open Word3 Word3.Ram BOne.Seven

/-! Exact slack converting the dyadic estimates to N, the number of
input sites. The rounding and a complete logarithmic cost factor
are accounted for before comparing decimal powers. -/
variable {κ p m J b w s : ℕ} [Fact p.Prime] {T : Size.Parameters κ p m J b}
open Emitter
namespace Grid
variable {A : Size.Plan T}
variable (x : Grid A w)

theorem range : x.base^(unit-1) ≤ x.N ∧ x.N ≤ x.base^unit := by
  have h := repeated_range (m:=m) (s:=x.reps) (a:=unit)
    (Fact.out : p.Prime).one_lt (by decide) ((by decide : unit ≤ 1000000000).trans T.size)
  simp only [base,Size.level,N,Size.largest,←pow_mul]
  unfold volume at h
  rw [Nat.mul_comm (Seven.length p m*x.reps) (unit-1),Nat.mul_comm (Seven.length p m*x.reps) unit]
  exact h

theorem high : 100 ≤ x.base := by
  have hm := T.positive
  have hd := T.size
  have h : 7 ≤ Seven.length p m*x.reps :=
    (by omega : 7 ≤ digits p).trans ((Nat.le_mul_of_pos_left _ hm).trans
      (Nat.le_mul_of_pos_right _ x.pos))
  exact (by decide : 100 ≤ (2:ℕ)^7).trans (Nat.pow_le_pow_right (by decide) h)

theorem bpos : 0 < x.base := (by decide : 0 < 100).trans_le x.high
theorem covered : x.N ≤ x.room := x.range.2.trans
  (Nat.pow_le_pow_right x.bpos (by decide : unit ≤ memBits+3))

theorem words_le : x.words ≤ 2*x.base^(memBits+3) := by
  rw [words,two_mul]
  exact Nat.add_le_add x.covered le_rfl

theorem output_le : Emitter.card p m x.reps ≤ x.room :=
  Emitter.size.trans (Nat.pow_le_pow_right x.bpos (Nat.le_add_right _ 3))

theorem bounded : x.words ≤ (x.N+2)^3 := by
  have hm : x.room ≤ x.N^2 := by
    refine (Nat.pow_le_pow_right x.bpos
      (by decide : memBits+3 ≤ (unit-1)*2)).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left x.range.1 _
  rw [words]
  nlinarith [Nat.zero_le (x.N^3)]

theorem budget_large : x.room ≤ x.base^(timeBits+6) := Nat.pow_le_pow_right x.bpos
  (by decide : memBits+3 ≤ timeBits+6)

theorem exponent_gap :
    (timeBits+6)*10000000 ≤ (unit-1)*18157961 ∧
    (memBits+3)*10000000 ≤ (unit-1)*16288231 := by decide +kernel

theorem exact_cells :
    Emitter.card p m x.reps = p^(memBits*m*x.reps) := by
  unfold Emitter.card Emitter.arity Emitter.Digit
  rw [Fintype.card_prod,symbol_size]
  simp only [H,Binary.Dg,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    ←pow_add,←Nat.add_mul,←pow_mul]
  rfl

theorem exact_card :
    Emitter.card p m x.reps ^ unit = x.N ^ memBits := by
  have h (a b m s p : ℕ) : (p^(b*m*s))^a = (p^(a*m*s))^b := by
    rw [←pow_mul,←pow_mul]
    exact congrArg (fun k : ℕ => p^k) (by ring)
  rw [x.exact_cells]
  exact h unit memBits m x.reps p

end Grid

end BOne.GridLemma
