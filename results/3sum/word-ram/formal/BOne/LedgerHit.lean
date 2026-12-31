import BOne.LedgerDest

/-! Each surviving match contributes one signed weighted term
or zero. This predicate is evaluated on the reconstructed word. -/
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
    (i : Fin (length T d t)) (q : Fin (card p m n))

def restored :=
  stitch T d t (listing T d t i).1 v

def payload :=
  if selected T d (restored T d t v i) then
    Names.gain T.g (b*n) d *
      (D.A (listing T d t i).2 * D.B ((parts T d t).y v j))
  else 0

def give :=
  delta (dest (Screen.decode T.book (restored T d t v i))) (payload T D d t v j i)

def expected (a : Missing T d t) (x : PairSite p m n) :=
  if (parts T d t).ok D P a v j x ∧
      stitch T d t a v = (T.book.encoding.blocks n).put (point D P q) ∧
      (T.book.encoding.blocks n).accept d (point D P q)
  then D.A x * D.B ((parts T d t).y v j) else 0

theorem packet :
    (if keep T D P d t v ∧ matchAt T D P d t v j i then give T D d t v j i q else 0) =
      Names.gain T.g (b*n) d * expected T D P d t v j q (listing T d t i).1 (listing T d t i).2 := by
  let w := restored T d t v i
  let a := (listing T d t i).1
  let x := (listing T d t i).2
  have h : keep T D P d t v ↔ viable T.book D P w := keep_iff T D P d t v a
  have e := deliver T D P d w q
  have z : matchAt T D P d t v j i ↔ (parts T d t).ok D P a v j x := match_iff T D P d t v j i
  have u : ((parts T d t).ok D P a v j x ∧ w = (T.book.encoding.blocks n).put (point D P q) ∧
      (T.book.encoding.blocks n).accept d (point D P q)) ↔
      (keep T D P d t v ∧ matchAt T D P d t v j i) ∧ q = dest (Screen.decode T.book w) ∧
        selected T d w := by rw [←e,h,z];tauto
  unfold give delta payload expected
  rw [mul_ite,mul_zero]
  simp only [←ite_and]
  exact equal_choice (by simpa only [and_assoc] using! u.symm)

def gathered :=
  ∑ i ∈ hitSet T D P d t v j, give T D d t v j i q

def emitTask : Task T n (card p m n) where
  cost d t v j := Join.hits T D P d t v j
  value d t v j q := gathered T D P d t v j q

theorem gathered_eq :
    (if keep T D P d t v then gathered T D P d t v j q else 0) =
      Names.gain T.g (b*n) d *
        ∑ a : Missing T d t, ∑ x : PairSite p m n, expected T D P d t v j q a x := by
  rw [←Fintype.sum_prod_type' (expected T D P d t v j q),←Equiv.sum_comp (listing T d t),mul_sum]
  have e : (if keep T D P d t v then gathered T D P d t v j q else 0) =
      ∑ i : Fin (length T d t), if keep T D P d t v ∧ matchAt T D P d t v j i then
        give T D d t v j i q else 0 := by
    rw [←sum_filter]
    by_cases h : keep T D P d t v
    · rw [ite_eq_left h,gathered]
      refine sum_congr ?_ fun _ _ => rfl
      ext
      rw [mem_hit,mem_filter]
      simp [h]
    · rw [ite_eq_right h]
      simp [h]
  rw [e]
  exact sum_congr rfl fun i _ => packet T D P d t v j i q

end BOne.Join
