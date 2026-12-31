import BOne.IntegerLayer
import BOne.Windows

/-! Assemble all layer types with signed coefficients; divide exactly
once and subtract the nonzero-key ledger for that same pair of shifts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open scoped Classical
namespace BOne.Layer
open Word3 Word3.Transform Finset Round Shell BOne.Flag

variable {H E U C V K O W F : Type} [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
  [AddCommGroup C] [Field K] [AddCommGroup V] [Module K V]
  [Fintype H] [Fintype E] [Fintype U] [Fintype F] [DecidableEq C]
  {k r J b a c : ℕ}
  (R : Encoding (Pt H E U) W O (Grid V J)) (g : Change K V J)
  {A : Kernel C F (·+·)} (L : Integral A) (S : Matrix H E U O V J b k r)
  (hb : b ≤ J)
  (D : Inputs H E U C (J*((a+c)*k))) (P : Shift H E U C (J*((a+c)*k)))

def sumAll (a c : ℕ)
    (D : Inputs H E U C (J*((a+c)*k))) (P : Shift H E U C (J*((a+c)*k)))
    (z : Points H E U (J*((a+c)*k))) (t : Fin (J*((a+c)*k)) → C) : ℤ :=
  ∑ i : Shape J (J*((a+c)*k)),
    if hi : coeff (b*(J*((a+c)*k))) i ≠ 0 then
      coeff (b*(J*((a+c)*k))) i * answer R g L S hb a c D P i hi z t
    else 0

theorem sum_exact (hs : S.Valid (Table.lift (coeffs R g)))
    (z : Points H E U (J*((a+c)*k))) (t : Fin (J*((a+c)*k)) → C) :
    sumAll R g L S hb a c D P z t / (denominator S L (a+c):ℤ) =
    (R.blocks (J*((a+c)*k))).names.folded g (b*(J*((a+c)*k))) (D.vector P t) z := by
  let N := (R.blocks (J*((a+c)*k))).names
  let s := J*((a+c)*k)
  have e : sumAll R g L S hb a c D P z t = (denominator S L (a+c):ℤ) *
      N.folded g (b*s) (D.vector P t) z := by
    rw [sumAll,Names.folded,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : coeff (b*s) i ≠ 0
    · rw [dite_eq_left hi,scaled R g L S hb D P i hi z t hs]
      exact mul_left_comm ..
    · have hi' : coeff (b*s) i = 0 := not_not.mp hi
      rw [dite_eq_right hi,hi',zero_mul,mul_zero]
  rw [e]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast (denominator_pos L S _).ne')

variable [Fintype V]
theorem cell (hs : S.Valid (Table.lift (coeffs R g)))
    (hn : 0 < b*(J*((a+c)*k))) (w : ∀ d, Windows R d)
    (z : Site (Fin (J*((a+c)*k)) → H) (Fin (J*((a+c)*k)) → E))
    (y : Fin (J*((a+c)*k)) → H) :
    let s := J*((a+c)*k)
    let p := D.request P z y
    sumAll R g L S hb a c D P p (D.field P p) / (denominator S L (a+c):ℤ) -
      (∑ d ∈ (depth g).live (b*s) s,
        Names.gain g (b*s) d * (Windows.tensor w d).ledger D P p) = D.raw z y := by
  intro s p
  rw [sum_exact R g L S hb D P hs]
  exact D.dictionary_recovery P _ g (Windows.tensor w) hn z y

end BOne.Layer
