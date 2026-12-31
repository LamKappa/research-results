import BOne.GridNet

/-! All requested values of equation (1), including selection of
both maps, normalized dense computation and explicit corrections. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Size.Plan
open Word3 Word3.Ram BOne.Seven BOne.Arrays
variable {κ p m J b : ℕ} [hp : Fact p.Prime] {T : Parameters κ p m J b} (A : Plan T)
open BOne.Emitter
variable {X : Type} {B : Context X} {s n : X → ℕ}
  {D : (x : X) → Seven.Data p m (s x)}

theorem evaluator (h : Readable B p m s D)
    (align : ∀ x, s x = A.depth (n x)) (big : ∀ x, 100 ≤ level p m (s x))
    (pos : ∀ x, 0 < s x) :
    Paid B (fun x => level p m (s x)^(memBits+3))
      (fun x => level p m (s x)^(timeBits+5)) (M:=widthAt p m s)
      (fun x => Emitter.raw (D x)) := by
  have st (x : X) : s x = scoreBits * A.frontNo (n x) :=
    ((align x).trans (A.scored (n x))).trans (split_powers 0 _).2.2
  have cmd := Emitter.with_maps T.design (u:=fun x => A.frontNo (n x)) A.score
    (le_trans (by decide) T.size) T.positive pos h st big
    ((NatFast.const B 4).mul (cells_fast p m h.length)) (fee_test p m s)
    (A.use_selected (n:=n) h align big pos)
  refine cmd.enlarge ?_ ?_
  · intro x
    have z : 4*Join.cells p m s x + 20*Join.cells p m s x = 24*Join.cells p m s x := by omega
    have u := le_trans (by decide : 24 ≤ 100) (big x)
    exact z.le.trans ((Nat.mul_le_mul_right (Join.cells p m s x) u).trans_eq
      (pow_succ' (level p m (s x)) (memBits+2)).symm)
  · intro x
    exact Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 100) (big x))
      (by decide : timeBits+3 ≤ timeBits+5)

end BOne.Size.Plan
