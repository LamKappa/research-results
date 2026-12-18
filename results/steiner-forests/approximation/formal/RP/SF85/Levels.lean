import RP.SF85.GreedyRank
/-! Replace the threshold integral in §8 by an identity of finite sums. -/
namespace R85
noncomputable section
open Finset
open scoped Classical

theorem levels_exist (T : Finset ℚ) (h : ∀ t ∈ T, 0 ≤ t) :
    ∃ d : ℚ → ℚ, (∀ t ∈ T, 0 ≤ d t) ∧ ∀ x ∈ T, (∑ t ∈ T, if t ≤ x then d t else 0) = x := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he|hne
    · subst T
      exact ⟨fun _ => 0,by simp,by simp⟩
    obtain ⟨t,ht,hmax⟩ := T.exists_max_image id hne
    simp only [id_eq] at hmax
    obtain ⟨d,hd,hs⟩ := ih (T.erase t) (erase_ssubset ht) (fun i hi => h i (mem_erase.mp hi).2)
    have hle : ∑ i ∈ T.erase t, d i ≤ t := by
      rcases (T.erase t).eq_empty_or_nonempty with he|hn
      · rw [he,sum_empty]
        exact h _ ht
      obtain ⟨j,hj,hm⟩ := (T.erase t).exists_max_image id hn
      simp only [id_eq] at hm
      have eq := hs j hj
      rw [sum_ite_of_true (fun i hi => hm i hi)] at eq
      rw [eq]
      exact hmax _ (mem_erase.mp hj).2
    let f := fun i => if i=t then t - ∑ j ∈ T.erase t, d j else d i
    refine ⟨f,?_,?_⟩
    · intro i hi
      by_cases he : i=t
      · simpa [f,he] using (sub_nonneg.mpr hle)
      · simpa [f,he] using hd i (mem_erase.mpr ⟨he,hi⟩)
    intro x hx
    rw [← add_sum_erase T _ ht]
    have eq : ∑ i ∈ T.erase t, (if i ≤ x then f i else 0) =
        ∑ i ∈ T.erase t, (if i ≤ x then d i else 0) := by
      apply sum_congr rfl
      intro i hi
      simp [f,(mem_erase.mp hi).1]
    rw [eq]
    by_cases he : x=t
    · subst x
      rw [sum_ite_of_true (fun i hi => hmax i (mem_erase.mp hi).2)]
      simp [f]
    · have hl : ¬ t ≤ x := fun htx => he (le_antisymm (hmax x hx) htx)
      rw [ite_eq_right hl,zero_add,hs x (mem_erase.mpr ⟨he,hx⟩)]

theorem levels_sum {I : Type} (T : Finset ℚ) (d : ℚ → ℚ)
    (h : ∀ x ∈ T, (∑ t ∈ T, if t ≤ x then d t else 0) = x)
    (A : Finset I) (w a : I → ℚ) (hw : ∀ i ∈ A, w i ∈ T) :
    ∑ i ∈ A, w i * a i = ∑ t ∈ T, d t * ∑ i ∈ above w A t, a i := by
  simp only [above,sum_filter,mul_sum]
  rw [sum_comm (s:=T)]
  apply sum_congr rfl
  intro i hi
  calc
    _ = (∑ t ∈ T, if t ≤ w i then d t else 0)*a i := by rw [h _ (hw i hi)]
    _ = _ := by simp only [sum_mul,ite_mul,mul_ite,zero_mul,mul_zero]

theorem level_majorization {I L : Type} (A : Finset I) (B : Finset L)
    (w a : I → ℚ) (v c : L → ℚ) (hw : ∀ i ∈ A, 0 ≤ w i) (hv : ∀ j ∈ B, 0 ≤ v j)
    (dom : ∀ t : ℚ, (∑ i ∈ above w A t, a i) ≤ ∑ j ∈ above v B t, c j) :
    ∑ i ∈ A, w i * a i ≤ ∑ j ∈ B, v j * c j := by
  let T := A.image w ∪ B.image v
  have hn : ∀ t ∈ T, 0 ≤ t := by
    intro t ht
    rcases mem_union.mp ht with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact hw i hi
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact hv j hj
  obtain ⟨d,hd,h⟩ := levels_exist T hn
  rw [levels_sum T d h A w a (fun i hi => mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩)),
      levels_sum T d h B v c (fun j hj => mem_union_right _ (mem_image.mpr ⟨j,hj,rfl⟩))]
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (dom t) (hd t ht)
end
end R85
