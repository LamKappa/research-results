import BOne.ViewCount
import BOne.JoinRun

/-! Sum the charged visits exactly before applying exponential
bounds. The final term is supplied separately for count and emit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)

variable {M : ℕ} (R : Task T n M)
variable (D : Seven.Data p m n) (P : Certificate.Dye p m n)
    (d : ShiftWord p m J n) (t : Tag p m n)

def extras := ∑ v, if keep T D P d t v then ∑ j, R.cost d t v j else 0

def extraCost := ∑ d ∈ T.Active n, ∑ t, extras T R D P d t

theorem view_price :
    ∑ v, viewCost T R D P d t v =
      kept T D P d t * Fintype.card (GridSite p m n) + extras T R D P d t := by
  rw [extras,kept,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : keep T D P d t v <;> simp [viewCost,rowTotal,h]

theorem visit_price :
    totalCost T R D P =
      Fintype.card (ShiftWord p m J n) +
      ((T.Active n).card * Fintype.card (Tag p m n) +
        (2*((∑ d ∈ T.Active n, (T.pane d).missing)*Fintype.card (PairSite p m n) *
              (depth p m n+1)) +
        ((∑ d ∈ T.Active n, (T.pane d).views) +
        ((chosen T.book (T.Active n) D P).card * Fintype.card (GridSite p m n) +
          extraCost T R D P)))) := by
  rw [totalCost,←kept_all T D P,extraCost]
  simp only [shiftCost,tagCost,view_price,sum_add_distrib,sum_const,smul_eq_mul]
  simp_rw [←mul_sum,←sum_mul,sum_length,sum_seen]
  rw [←sum_mul]

theorem fewer_tags (n : ℕ) :
    (T.Active n).card * Fintype.card (Tag p m n) ≤
      ∑ d ∈ T.Active n, (T.pane d).views := by
  have h (d : ShiftWord p m J n) :
      Fintype.card (Tag p m n) ≤ (T.pane d).views := by
    rw [←sum_seen]
    have b (t : Tag p m n) : 1 ≤ Fintype.card (Seen T d t) :=
      Fintype.card_pos_iff.mpr ⟨fun i => (nonemptyR T (d i,t i)).some⟩
    simpa using sum_le_sum (s:=univ) (fun i _ => b i)
  simpa using sum_le_sum (s:=T.Active n) (fun i _ => h i)

theorem extra_count :
    extraCost T (countTask T D P) D P =
      (chosen T.book (T.Active n) D P).card * Fintype.card (GridSite p m n) := by
  rw [extraCost,←kept_all T D P,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [kept,sum_mul,extras]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : keep T D P d t v <;> simp [h,countTask]

end BOne.Join
