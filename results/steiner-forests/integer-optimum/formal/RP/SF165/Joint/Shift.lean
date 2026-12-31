import RP.SF167.MinimumClosure

/-! A finite implementation of the common strategy. A least maximizer
prevents a zero-duration coordinate from forcing the wrong comparison. -/
namespace R65.Smooth
noncomputable section
open R67 R67.Closure Finset
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] [QCode X]
  {a : X → X → Prop} {y w v f : X → ℚ} {A B : Finset X} {i j k : ℕ}

omit [Fintype X] [QCode X] in
theorem left (ha : Closed a A) (hb : Closed a B) : Closed a (A ∩ B) := by
  intro x hx z he
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨ha _ h₁ _ he,hb _ h₂ _ he⟩
omit [Fintype X] [QCode X] in
theorem right (ha : Closed a A) (hb : Closed a B) : Closed a (A ∪ B) := by
  intro x hx z he
  rcases mem_union.mp hx with h|h
  · exact mem_union_left _ (ha _ h _ he)
  · exact mem_union_right _ (hb _ h _ he)

omit [Fintype X] [QCode X] in
theorem nest (hm : ∀ x,w x ≤ v x) (hw : Least a w A) (hv : Least a v B) :
    A ⊆ B := by
  have hu := (hv.2 (A ∪ B) (right hw.1 hv.1)).1
  have h : (∑ x ∈ A \ B,w x) ≤ ∑ x ∈ A \ B,v x :=
    sum_le_sum fun x _ => hm x
  have h₁ := sum_sdiff_eq_sub (f:=w) (show A ∩ B ⊆ A from inter_subset_left)
  have h₂ := sum_sdiff_eq_sub (f:=v) (show B ⊆ A ∪ B from subset_union_right)
  rw [sdiff_inter_self_left] at h₁
  rw [union_sdiff_right] at h₂
  have he : worth w A ≤ worth w (A ∩ B) := by
    unfold worth at hu ⊢
    linarith only [h₁,h₂,h,hu]
  exact ((hw.2 _ (left hw.1 hv.1)).2 he).trans inter_subset_right

def score (y w : X → ℚ) (j : ℕ) (x : X) := y x * (w x - 10*(j:ℚ))
def play (a : X → X → Prop) (y w : X → ℚ) (j : ℕ) := result a (score y w j)
def see (A : Finset X) (x : X) : ℚ := if x ∈ A then 1 else 0

theorem played (a : X → X → Prop) (y w : X → ℚ) (j : ℕ) :
    Least a (score y w j) (play a y w j) := Closure.exact ..

theorem step (hy : ∀ x,0 ≤ y x) (hm : ∀ x,w x ≤ v x + 10) (j : ℕ) :
    play a y w (j+1) ⊆ play a y v j := by
  apply nest _ (played ..) (played ..)
  intro x
  apply mul_le_mul_of_nonneg_left _ (hy x)
  push_cast
  linarith only [hm x]

omit [Fintype X] [QCode X] in
theorem see_nn (A : Finset X) (x : X) : 0 ≤ see A x := by unfold see; split <;> norm_num

omit [Fintype X] [QCode X] in
theorem see_one (A : Finset X) (x : X) : see A x ≤ 1 := by unfold see; split <;> norm_num

omit [Fintype X] [QCode X] in
theorem see_le (h : A ⊆ B) (x : X) : see A x ≤ see B x := by
  by_cases hx : x ∈ A
  · simp [see,hx,h hx]
  · rw [see,ite_eq_right hx]
    exact see_nn _ _

end
end R65.Smooth
