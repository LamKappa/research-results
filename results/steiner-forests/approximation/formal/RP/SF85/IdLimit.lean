import RP.SF85.LPSize

/-! A written variable name only traverses the fixed depth of the recorded row tree. -/
namespace R85.Matrix
open Finset
variable {E D I : Type} {m n : ℕ}

def Id.height : Id E D → ℕ
  | .child _ i => i.height+1
  | _ => 0

def Form.depthOK (n : ℕ) (f : Form (Id E D)) :=
  ∀ t ∈ f.terms, t.1.height ≤ n

def IdLimit (n : ℕ) (l : Rows (Id E D)) :=
  ∀ r ∈ l, r.left.depthOK n ∧ r.right.depthOK n

theorem child_height (i : Slot) (f : Form (Id E D)) (h : f.depthOK n) :
    (f.rename (.child i)).depthOK (n+1) := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact Nat.succ_le_succ (h _ hs)

theorem child_limit (i : Slot) {R : Rows (Id E D)} (h : IdLimit n R) :
    IdLimit (n+1) (renamed (.child i) R) := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact ⟨child_height _ _ (h _ hs).1,child_height _ _ (h _ hs).2⟩

theorem pair_limit {R S : Rows (Id E D)} (h : IdLimit n R) (k : IdLimit n S) :
    IdLimit n (R ++ S) :=
  fun _ ht => (List.mem_append.mp ht).elim (h _) (k _)

theorem many_limit [QCode I] {A : Finset I} {f : I → Rows (Id E D)} (h : ∀ i, IdLimit n (f i)) :
    IdLimit n (each A f) := by
  intro t ht
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  exact h _ _ hi

variable {V : Type} [Fintype V] [Fintype E] [Fintype D]
    [DecidableEq V] [DecidableEq E] [DecidableEq D] [QCode V] [QCode E] [QCode D]
    (g : Net V E D) (a : Front E D) (es : List E)

omit [QCode D] [DecidableEq E] [DecidableEq D] [Fintype D] in
theorem root_limit : IdLimit n (root E D) := by
  apply many_limit
  intro e
  simp [IdLimit,Form.depthOK,Form.var,Form.constant,Id.height]

omit [DecidableEq E] [DecidableEq D] in
theorem support_limit (P : Finset E) : IdLimit n (supports g P) := by
  refine pair_limit (many_limit ?_) (many_limit ?_)
  · intro e
    simp [IdLimit,Form.depthOK,Form.var,Form.constant,Id.height]
  intro d
  refine pair_limit (many_limit ?_) (many_limit ?_)
  · intro e
    simp [IdLimit,Form.depthOK,Form.var,Form.times,Id.height]
  intro v
  simp [IdLimit,Form.depthOK,Form.constant,Form.sum,Id.height]

omit [DecidableEq D] in
theorem tree_limit (n : ℕ) (P : Finset E) : IdLimit n (subtree g a es n P) := by
  induction n generalizing P with
  | zero => exact support_limit _ _
  | succ n ih =>
    rw [subtree]
    refine pair_limit (support_limit _ _) (pair_limit (pair_limit ?_ ?_) (many_limit ?_))
    · apply many_limit
      intro i
      simp [IdLimit,Form.depthOK,Form.var,Form.constant,Id.height]
    · simp [IdLimit,control,Form.depthOK,Form.var,Form.times,Form.shift,total,
        Form.constant,Form.plus,earnings,Form.sum,Function.comp_def,Id.height]
      refine ⟨?_,?_,?_⟩
      · rintro _ _ (⟨_,rfl,_⟩|⟨rfl,_⟩) <;> simp [Id.height]
      · rintro _ _ (⟨rfl,_⟩|⟨_,_,rfl,_⟩) <;> simp [Id.height]
      · rintro _ _ (⟨_,rfl,_⟩|⟨_,rfl,_⟩) <;> simp [Id.height]
    intro i
    refine pair_limit (pair_limit (many_limit ?_) ?_) (child_limit _ (ih _))
    · intro e
      simp [IdLimit,Form.depthOK,Form.var,Id.height]
    simp [IdLimit,Form.depthOK,Form.plus,Form.rename,total,rebate,Form.sum,
      Id.height,Function.comp_def]
    rintro _ _ (⟨_,rfl,_⟩|⟨_,_,rfl,_⟩) <;> simp [Id.height]

theorem output_limit : IdLimit depth (Solver.program g).rows ∧
    (Solver.program g).minimize.depthOK depth := by
  have hm : (Solver.program g).minimize=total g Id.original := by
    rw [Solver.program];split
    · split <;> rfl
    rfl
  rw [hm]
  refine ⟨?_,by simp [total,Form.sum,Form.depthOK,Id.height]⟩
  have h1 : IdLimit depth (Solver.initialRows g).rows :=
    pair_limit root_limit (support_limit _ _)
  rw [Solver.program]
  split
  · split
    · exact h1
    exact pair_limit root_limit (tree_limit _ _ _ _ _)
  exact h1
end R85.Matrix

