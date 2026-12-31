import RP.Ticket.Branch
namespace Tickets
open Finset
variable {I : Type} [DecidableEq I]
variable {S : Finset I} {F : Fam I} {w u : I → ℚ}

def unitRange (w : I → ℚ) : Prop := ∀ i, 0 ≤ w i ∧ w i ≤ 1

def cleared (w : I → ℚ) (S : Finset I) := ∏ i ∈ S,w i
def skip (w : I → ℚ) (S : Finset I) := 1-cleared w S
def miss (w : I → ℚ) (F : Fam I) := ∏ S ∈ F, skip w S

theorem cleared_unit (h : unitRange w) (S : Finset I) :
    0 ≤ cleared w S ∧ cleared w S ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [cleared]
  | @insert i S hi ih =>
    unfold cleared at *
    rw [prod_insert hi]
    exact ⟨mul_nonneg (h _).1 ih.1,(mul_le_of_le_one_left ih.1 (h _).2).trans ih.2⟩

theorem miss_nn (h : unitRange w) (F : Fam I) : 0 ≤ miss w F :=
  prod_nonneg fun _ _ => sub_nonneg.mpr (cleared_unit h _).2

def toggle (w : I → ℚ) (i : I) (q : ℚ) : I → ℚ := fun j => if j=i then q else w j

theorem toggle_range (h : unitRange w) {q : ℚ} (h₁ : 0 ≤ q) (h₂ : q ≤ 1) (i : I) :
    unitRange (toggle w i q) := by
  intro j
  unfold toggle
  split
  · exact ⟨h₁,h₂⟩
  exact h j

theorem skip_unchanged {i : I} (h : i ∉ S) (q : ℚ) :
    skip (toggle w i q) S = skip w S := by
  have e : ∀ j ∈ S, toggle w i q j = w j := by
    intro j hj
    exact ite_eq_right (show j ≠ i from fun he => h (he ▸ hj))
  unfold skip cleared
  rw [prod_congr rfl e]

theorem skip_linear (w : I → ℚ) (S : Finset I) (i : I) :
    w i * skip (toggle w i 1) S + (1-w i)*skip (toggle w i 0) S = skip w S := by
  by_cases h : i ∈ S
  · have aux (q : ℚ) : cleared (toggle w i q) S = q * ∏ j ∈ S.erase i, w j := by
      unfold cleared
      rw [← mul_prod_erase _ _ h]
      have he : ∀ j ∈ S.erase i, toggle w i q j = w j :=
        fun j hj => ite_eq_right (mem_erase.mp hj).1
      rw [prod_congr rfl he]
      simp [toggle]
    unfold skip
    rw [aux,aux]
    unfold cleared
    rw [← mul_prod_erase _ _ h]
    ring
  rw [skip_unchanged h,skip_unchanged h]
  ring

theorem miss_linear (w : I → ℚ) (hs : separate F) (i : I) :
    w i*miss (toggle w i 1) F+(1-w i)*miss (toggle w i 0) F=miss w F := by
  by_cases h : i ∈ hull F
  · obtain ⟨X,hX,hi⟩ := mem_hull.mp h
    have he (q : ℚ) : ∀ Y ∈ F.erase X, skip (toggle w i q) Y=skip w Y := by
      intro Y hY
      obtain ⟨hn,hy⟩ := mem_erase.mp hY
      exact skip_unchanged (disjoint_left.mp (hs _ hX _ hy hn.symm) hi) _
    unfold miss
    rw [← mul_prod_erase _ _ hX,← mul_prod_erase _ (skip (toggle w i 0)) hX,
      ← mul_prod_erase _ (skip w) hX,prod_congr rfl (he 1),prod_congr rfl (he 0)]
    rw [← mul_assoc,← mul_assoc,← add_mul,skip_linear]
  have he (q : ℚ) : ∀ Y ∈ F, skip (toggle w i q) Y=skip w Y :=
    fun Y hy => skip_unchanged (fun hi => h (mem_hull.mpr ⟨Y,hy,hi⟩)) _
  unfold miss
  rw [prod_congr rfl (he 1),prod_congr rfl (he 0)]
  ring

omit [DecidableEq I] in
theorem broken (h : ∀ s ∈ F, ∃ j ∈ s, w j = 0) :
    miss w F=1 := by
  apply Finset.prod_eq_one
  intro s hs
  obtain ⟨j,hj,he⟩ := h s hs
  exact sub_eq_self.mpr (Finset.prod_eq_zero hj he)

end Tickets
