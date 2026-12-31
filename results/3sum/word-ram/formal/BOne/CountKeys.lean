import BOne.MemFilter

/-! Relate the exact number of emitted hits to the score
definition. Multiplicity is the number of physical records, not
the number of distinct keys. -/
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

variable (v : Seen T d t) (j : GridSite p m n)

theorem mem_hit (i : Fin (length T d t)) :
    i ∈ hitSet T D P d t v j ↔ matchAt T D P d t v j i := by
  exact select_iff

theorem hit_total :
    (if keep T D P d t v then Join.hits T D P d t v j else 0) =
    ∑ a : Missing T d t, ∑ x : PairSite p m n,
      if validKey T.book D P d ⟨t,a,v⟩ j x then 1 else 0 := by
  rw [←Fintype.sum_prod_type' (fun (a : Missing T d t) (x : PairSite p m n) =>
    if validKey T.book D P d ⟨t,a,v⟩ j x then (1:ℕ) else 0)]
  rw [←Equiv.sum_comp (listing T d t)]
  have e : Join.hits T D P d t v j =
      ∑ i : Fin (length T d t), if i ∈ hitSet T D P d t v j then 1 else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    simp [Join.hits]
  rw [e]
  by_cases h : keep T D P d t v
  · rw [ite_eq_left h]
    refine sum_congr rfl fun i _ => ?_
    have z := valid_iff T D P d t v j i
    exact equal_choice ((mem_hit T D P d t v j i).trans ((and_iff_right h).symm.trans z))
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro i _
    exact ite_eq_right (fun g => h ((valid_iff T D P d t v j i).mpr g).1)

def passed := if keep T D P d t v then ∑ j, Join.hits T D P d t v j else 0

theorem across :
    (∑ t : Tag p m n, ∑ v : Seen T d t, passed T D P d t v) = matchesFor T.book D P d := by
  change _ = ∑ a : (Σ t : Tag p m n, Missing T d t × Seen T d t),
    ∑ j : GridSite p m n, ∑ x : PairSite p m n,
      if validKey T.book D P d a j x then 1 else 0
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  conv_rhs => rw [sum_comm]
  have e : passed T D P d t v = ∑ j, if keep T D P d t v then Join.hits T D P d t v j else 0 := by
    by_cases h : keep T D P d t v <;> simp [h,passed]
  exact e.trans (sum_congr rfl fun j _ => hit_total T D P d t v j)

theorem amount :
    totalValue T (countTask T D P) D P = fun _ => (((∑ d ∈ T.Active n, matchesFor T.book D P d):ℕ):ℤ) := by
  funext j
  simp only [totalValue,shiftValue,tagValue,viewValue,rowValue,countTask,←across T D P,passed,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]

end BOne.Join
