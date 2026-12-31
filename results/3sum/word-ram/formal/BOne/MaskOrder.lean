import BOne.SingleRead

/-! Mixed-radix positions of the list of jobs, in precisely the
order used for the mathematical witness selector. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}

variable {n : ℕ}

theorem grid_at {A B : Type} (a : List A) (b : List B)
    (i j : ℕ) (u : i < a.length) (v : j < b.length) :
    (a ×ˢ b)[j+b.length*i]? = some (a[i],b[j]) := by
  induction a generalizing i with
  | nil => simp at u
  | cons x a ih =>
    rw [List.product_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero,List.getElem?_append_left (by simpa using v),
        List.getElem?_map,List.getElem?_eq_getElem v]
      rfl
    | succ i =>
      have p : i < a.length := by simpa using u
      rw [Nat.mul_succ,List.getElem?_append_right (by rw [List.length_map];omega),
        List.length_map,show j+(b.length*i+b.length)-b.length = j+b.length*i by omega,
        ih i p]
      rfl

def qty (n : ℕ) := width n * width n * 16
def pairAt (j : Fin 16) := (swatches ×ˢ swatches).get j
def jobAt (i : Fin (qty n)) : Job n :=
  let a := (finProdFinEquiv (m:=width n*width n) (n:=16)).symm i
  (finProdFinEquiv.symm a.1,pairAt a.2)

theorem qty_eq (n : ℕ) : (jobs n).length = qty n := by rw [jobs_total,qty,pow_two]

theorem bits_at (i : Fin (width n*width n)) :
    ((List.finRange (width n)) ×ˢ List.finRange (width n))[i.val]? =
      some (finProdFinEquiv.symm i) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (finProdFinEquiv (m:=width n) (n:=width n)).surjective i
  rw [Equiv.symm_apply_apply]
  have e := grid_at (List.finRange (width n)) (List.finRange (width n)) u.val v.val
    (by simpa using u.isLt) (by simpa using v.isLt)
  simp only [List.length_finRange,List.getElem_finRange] at e
  exact e

theorem job_at (i : Fin (qty n)) : (jobs n)[i.val]? = some (jobAt i) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (finProdFinEquiv (m:=width n*width n) (n:=16)).surjective i
  unfold jobAt
  rw [Equiv.symm_apply_apply]
  let l := List.finRange (width n) ×ˢ List.finRange (width n)
  have h : u.val < l.length := by
    unfold l;rw [List.length_product,List.length_finRange];exact u.isLt
  have e : l[u.val] = finProdFinEquiv.symm u :=
    Option.some.inj ((List.getElem?_eq_getElem h).symm.trans (bits_at u))
  have g := grid_at l (swatches ×ˢ swatches) u.val v.val h v.isLt
  rw [e] at g
  exact g

theorem tail_cons (i : Fin (qty n)) :
    (jobs n).drop i.val = jobAt i :: (jobs n).drop (i.val+1) := by
  have h : i.val < (jobs n).length := by rw [qty_eq];exact i.isLt
  have e := Option.some.inj ((List.getElem?_eq_getElem h).symm.trans (job_at i))
  rw [List.drop_eq_getElem_cons h,e]

end BOne.Single
