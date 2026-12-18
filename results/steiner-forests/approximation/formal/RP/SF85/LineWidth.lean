import RP.SF85.CellCount
namespace R85.Matrix
noncomputable section
open Finset
open scoped Classical
variable {V E D X Y : Type} [DecidableEq D] [QCode V] [QCode E] [QCode D]

open Form
variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype D]
    (g : Net V E D) {P : Finset E} {z : Values E D} {es : List E} {n : ℕ}
    {a : Front E D} {M : Market E D} {f : D → E → ℚ} {x : E → ℚ}

variable (a : Front E D) (es : List E)


def Width (w : ℕ) (rs : Rows X) :=
  ∀ r ∈ rs, r.left.terms.length + r.right.terms.length ≤ w

def width (m v : ℕ) := m*v+2*m+2

theorem width_join {b : ℕ} {R S : Rows X} (hr : Width b R) (hs : Width b S) :
    Width b (R ++ S) :=
  fun r h => (List.mem_append.mp h).elim (hr r) (hs r)
theorem width_each {I : Type} [QCode I] {b : ℕ} {A : Finset I} {f : I → Rows X}
    (h : ∀ i, Width b (f i)) : Width b (each A f) := by
  intro r hr
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hr
  exact h i r hi
theorem width_rename {b : ℕ} {σ : X → Y} {R : Rows X} (h : Width b R) :
    Width b (renamed σ R) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  simpa [Form.rename] using h _ ht

omit [DecidableEq E] in
omit [DecidableEq D] in
theorem basic_width (P : Finset E) :
    Width (width (Fintype.card E) (Fintype.card V)) (supports g P) := by
  apply width_join
  · apply width_each
    intro i
    simp [Width,constant,var,width]
  apply width_each
  intro d
  apply width_join
  · apply width_each
    intro i
    simp [Width,times,var,width]
  apply width_each
  intro v
  simp [Width,constant,Form.sum,width]
  omega

omit [DecidableEq D] [QCode V] in
theorem controls (P : Finset E) :
    Width (width (Fintype.card E) (Fintype.card V))
      (limits g es P ++ control g a es P) := by
  apply width_join
  · apply width_each
    intro i
    simp [Width,constant,var,width]
  have hh := observed_bound g es P
  unfold Net.letterBound at hh
  simp [Width,control,width,earnings,Form.sum,total,constant,var,times,Form.plus,Form.shift]
  omega

omit [DecidableEq D] [QCode V] in
theorem unit_width (P : Finset E) (i : Slot) :
    Width (width (Fintype.card E) (Fintype.card V)) (gate g a es P i) := by
  apply width_join
  · apply width_each
    intro j
    simp [Width,width,var]
  have hh := (card_le_card (inter_subset_right (s₁:=(receipts g a es P i).claim)
    (s₂:=observed g es P))).trans (observed_bound g es P)
  unfold Net.letterBound at hh
  simp [Width,rebate,Form.plus,Form.sum,total,Form.rename,width]
  omega

omit [DecidableEq D] in
theorem tree_width (n : ℕ) (P : Finset E) :
    Width (width (Fintype.card E) (Fintype.card V)) (subtree g a es n P) := by
  induction n generalizing P with
  | zero => exact basic_width _ _
  | succ n ih =>
    rw [subtree]
    exact width_join (basic_width _ _) (width_join (controls _ _ _ _)
      (width_each fun i => width_join (unit_width _ _ _ _ _) (width_rename (ih _))))

theorem system_width :
    Width (width (Fintype.card E) (Fintype.card V)) (system g).rows := by
  apply width_join _ (tree_width _ _ _ _ _)
  apply width_each
  intro i
  simp [Width,width,var,constant]
end
end R85.Matrix

