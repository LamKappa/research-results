import RP.SF165LP.SparFlow
import RP.SF167.Support

/-! Charge one unit for each inequality and each term occurrence.
Both sides count, including repeated occurrences of the same variable. -/
namespace R65.Journal.Spar
noncomputable section
open R67 R67.Matrix Finset
open scoped Classical

variable {X I : Type}

def cells (l : Rows X) : List (X × ℚ) :=
  l.flatMap fun r => r.left.terms ++ r.right.terms

def size (l : Rows X) : ℕ := l.length + (cells l).length

theorem terms_eq (l : Rows X) : (cells l).length = Solver.numberOfTerms l := by
  simp only [cells,List.length_flatMap,List.length_append,Solver.numberOfTerms]

@[simp] theorem size_nil : size ([] : Rows X) = 0 := rfl

@[simp] theorem size_cons (r : Line X) (l : Rows X) :
    size (r :: l) = 1 + r.left.terms.length + r.right.terms.length + size l := by
  simp only [size,cells,List.flatMap_cons,List.length_append,List.length_cons]
  omega

theorem size_append (l r : Rows X) : size (l ++ r) = size l + size r := by
  simp only [size,cells,List.flatMap_append,List.length_append]
  omega

theorem size_each [QCode I] (s : Finset I) (f : I → Rows X) :
    size (each s f) = ∑ i ∈ s, size (f i) := by
  simp only [size,cells,each,List.length_flatMap,List.flatMap_assoc,serial_sum,
    Finset.sum_add_distrib]

theorem size_rename (σ : X → X) (l : Rows X) :
    size (renamed σ l) = size l := by
  simp only [size,cells,renamed,List.length_map,List.flatMap_map,List.length_flatMap,
    List.length_append,Form.rename]

theorem size_each_le [QCode I] (s : Finset I) (f : I → Rows X) {m : ℕ}
    (h : ∀ i ∈ s, size (f i) ≤ m) : size (each s f) ≤ s.card*m := by
  rw [size_each]
  exact (sum_le_sum h).trans_eq (by simp)

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [QCode D]
  (g : Net V E D)

omit [Fintype D] [QCode D] in
theorem size_block (P : Finset E) (d : D) :
    size (blockRows g P d) ≤ 2*Fintype.card V + 4*Fintype.card E := by
  rw [blockRows,size_each]
  have hp : (g.parts P).card ≤ Fintype.card V :=
    card_image_le.trans_eq (card_univ (α:=V))
  calc
    _ = ∑ W ∈ g.parts P, (2 + 2 * (incident g W).card) := by
      apply sum_congr rfl
      intro W _
      simp only [size_cons,size_nil,Form.sum,Form.constant,List.length_map,length_serial,
        List.length_nil]
      omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,← mul_sum,smul_eq_mul]
      have hh := sum_incident g P
      omega

/-- The count uses actual block incidences, not a product of
the row count with a maximum possible row width. -/
theorem size_support (P : Finset E) :
    size (supportRows g P) ≤ Fintype.card E*4 +
      Fintype.card D * (Fintype.card E*6 + (2*Fintype.card V + 4*Fintype.card E)) := by
  rw [supportRows,size_append]
  apply Nat.add_le_add
  · rw [capacities,← card_univ (α:=E)]
    exact size_each_le _ _ (fun _ _ => le_rfl)
  · rw [← card_univ (α:=D)]
    apply size_each_le
    intro d _
    rw [size_append]
    refine Nat.add_le_add ?_ (size_block g P d)
    rw [guarded,← card_univ (α:=E)]
    exact size_each_le _ _ (fun _ _ => le_rfl)

end
end R65.Journal.Spar
