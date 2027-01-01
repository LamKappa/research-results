import RP.SF165LP.SparSize

/-! Delete explicit zero coefficients and count distinct column names
by all occurrences, including the objective. -/
namespace R65.Journal.Spar
noncomputable section
open R67 R67.Matrix Finset
open scoped Classical

variable {X E D : Type}

def trim (f : Form X) : Form X :=
  ⟨f.base,f.terms.filter fun t => decide (t.2 ≠ 0)⟩

def strip (l : Rows X) : Rows X :=
  l.map fun r => ⟨trim r.left,trim r.right⟩

def clean (m : Problem E D) : Problem E D :=
  ⟨trim m.minimize, strip m.rows⟩

theorem real_trim (f : Form X) (z : X → ℝ) : (trim f).real z = f.real z := by
  rcases f with ⟨b,l⟩
  simp only [Form.real,trim]
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · simp only [List.map_cons,List.sum_cons,ih]
    next h =>
      have h0 : a.2 = 0 := by simpa using h
      rw [List.map_cons,List.sum_cons,h0,Rat.cast_zero,zero_mul,zero_add,ih]

theorem eval_trim (f : Form X) (z : X → ℚ) : (trim f).eval z = f.eval z := by
  have h := real_trim f (fun i => (z i : ℝ))
  rwa [Form.coerce,Form.coerce,Rat.cast_inj] at h

theorem real_strip (l : Rows X) (z : X → ℝ) :
    RealHolds (strip l) z ↔ RealHolds l z := by
  simp [RealHolds,strip,real_trim]

theorem terms_trim (f : Form X) : (trim f).terms.length ≤ f.terms.length :=
  List.length_filter_le _ _

theorem size_strip (l : Rows X) : size (strip l) ≤ size l := by
  induction l with
  | nil => exact le_rfl
  | cons r l ih =>
    change size (⟨trim r.left,trim r.right⟩ :: strip l) ≤ _
    rw [size_cons,size_cons]
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_left (terms_trim _) _) (terms_trim _)) ih

def terms (m : Problem E D) := m.minimize.terms ++ cells m.rows
def columns (m : Problem E D) := ((terms m).map Prod.fst).toFinset
def budget (m : Problem E D) := m.rows.length + (terms m).length + (columns m).card

theorem columns_le (m : Problem E D) : (columns m).card ≤ (terms m).length := by
  exact (List.toFinset_card_le _).trans_eq (List.length_map _)

theorem budget_le (m : Problem E D) :
    budget (clean m) ≤ 2 * (size m.rows + m.minimize.terms.length) := by
  have hv := columns_le (clean m)
  have hs := size_strip m.rows
  have ht := terms_trim m.minimize
  simp only [budget,terms,clean,size,List.length_append] at hv hs ⊢
  omega

theorem no_zero (m : Problem E D) : ∀ w ∈ terms (clean m), w.2 ≠ 0 := by
  intro w hw
  simp only [terms,clean,cells,strip,List.mem_append,List.mem_flatMap,List.mem_map,
    trim,List.mem_filter,decide_eq_true_eq] at hw
  rcases hw with h | ⟨r,⟨u,_,rfl⟩,hr⟩
  · exact h.2
  simp only [List.mem_filter,decide_eq_true_eq] at hr
  exact hr.elim (fun h => h.2) (fun h => h.2)

end
end R65.Journal.Spar
