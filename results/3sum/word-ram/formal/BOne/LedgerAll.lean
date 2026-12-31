import BOne.LedgerHit
import BOne.Subtraction

/-! The aggregate signed debit, with no interchange of valid
and invalid record sets. Post-checks cannot enlarge the budget
of visits proved for the unfiltered matches. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)
variable (D : Seven.Data p m n) (P : Certificate.Dye p m n)
    (d : ShiftWord p m J n) (t : Tag p m n)

variable (q : Fin (card p m n))

theorem by_tag :
    tagValue T (emitTask T D P) D P d t q =
      Names.gain T.g (b*n) d * ∑ a, ∑ v, ∑ j, ∑ x, expected T D P d t v j q a x := by
  unfold tagValue
  conv_rhs =>
    rw [sum_comm,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  conv_rhs =>
    rw [sum_comm,mul_sum]
  have e : viewValue T (emitTask T D P) D P d t v q =
      ∑ j, if keep T D P d t v then gathered T D P d t v j q else 0 := by
    by_cases h : keep T D P d t v <;> simp [viewValue,h,rowValue,emitTask]
  rw [e]
  exact sum_congr rfl fun j _ => gathered_eq T D P d t v j q

theorem aggregated :
    totalValue T (emitTask T D P) D P q = debt T D P q := by
  rw [totalValue,debt]
  refine sum_congr rfl fun d _ => ?_
  rw [shiftValue,Windows.ledger,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [by_tag]
  apply congrArg
  refine sum_congr rfl fun a _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  exact equal_choice Iff.rfl

theorem expanded :
    extraCost T (emitTask T D P) D P = ∑ d ∈ T.Active n, matchesFor T.book D P d := by
  unfold extraCost
  exact sum_congr rfl fun d _ => across T D P d

end BOne.Join
