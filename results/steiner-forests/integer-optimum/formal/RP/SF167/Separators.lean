import RP.SF167.Fundamental
import RP.SF167.Factors
/-! If each bit of a list is monotone in one of the two directions,
two bits suffice to distinguish a prescribed value from every unequal
entry. The two directions can be different for different bits. -/
namespace R67.Guard
noncomputable section
open Finset
open scoped Classical
variable {I D J : Type} [DecidableEq D]

def agrees (R : Finset D) (x y : Mask D) := ∀ d ∈ R, x d = y d
omit [DecidableEq D] in
theorem restrict {Q R : Finset D} {x y : Mask D} (h : agrees R x y) (hu : Q ⊆ R) :
    agrees Q x y := fun _ hd => h _ (hu hd)

omit [DecidableEq D] in
theorem all_agree (x : Mask D) (R : Finset D) : agrees R x x := fun _ _ => rfl

def forward (C : Finset I) (z : I → ℕ) (f : I → D → Prop) (d : D) :=
  ∀ i ∈ C, ∀ j ∈ C, z i ≤ z j → f i d → f j d
def backward (C : Finset I) (z : I → ℕ) (f : I → D → Prop) (d : D) :=
  ∀ i ∈ C, ∀ j ∈ C, z i ≤ z j → f j d → f i d

omit [DecidableEq D] in
theorem one_direction (C : Finset I) (z : I → ℕ) (f : I → D → Prop) :
    ∃ R : Finset D, R.card ≤ 1 ∧
      ∀ i ∈ C, (∀ j ∈ R, ¬ f i j) → ∀ d, forward C z f d → ¬ f i d := by
  let S := C.filter fun i => ∃ d, forward C z f d ∧ f i d
  by_cases he : S.Nonempty
  · obtain ⟨i,hi,hm⟩ := S.exists_min_image z he
    obtain ⟨hi,d,hd,hf⟩ := mem_filter.mp hi
    refine ⟨{d},by simp,fun j hj hh v hv h' => ?_⟩
    exact hh _ (mem_singleton_self d) (hd _ hi _ hj (hm j (mem_filter.mpr ⟨hj,_,hv,h'⟩)) hf)
  exact ⟨∅,by simp,fun i hi _ d hd hh => he ⟨i,mem_filter.mpr ⟨hi,_,hd,hh⟩⟩⟩

omit [DecidableEq D] in
theorem opposite_direction (C : Finset I) (z : I → ℕ) (f : I → D → Prop) :
    ∃ R : Finset D, R.card ≤ 1 ∧
      ∀ i ∈ C, (∀ j ∈ R, ¬ f i j) → ∀ d, backward C z f d → ¬ f i d := by
  let S := C.filter fun i => ∃ d, backward C z f d ∧ f i d
  by_cases he : S.Nonempty
  · obtain ⟨i,hi,hm⟩ := S.exists_max_image z he
    obtain ⟨hi,d,hd,hf⟩ := mem_filter.mp hi
    refine ⟨{d},by simp,fun j hj hh v hv h' => ?_⟩
    exact hh _ (mem_singleton_self d) (hd _ hj _ hi (hm j (mem_filter.mpr ⟨hj,_,hv,h'⟩)) hf)
  exact ⟨∅,by simp,fun i hi _ d hd hh => he ⟨i,mem_filter.mpr ⟨hi,_,hd,hh⟩⟩⟩

omit [DecidableEq D] in
theorem monotone_error (C : Finset I) (z : I → ℕ) (v : I → Mask D) (x : Mask D) (d : D)
    (h : forward C z (fun i j => v i j ≠ 0) d ∨ backward C z (fun i j => v i j ≠ 0) d) :
    forward C z (fun i j => v i j ≠ x j) d ∨ backward C z (fun i j => v i j ≠ x j) d := by
  rcases bit_cases (x d) with he|he
  · simpa [forward,backward,he] using h
  have hh (i : I) : v i d ≠ x d ↔ v i d = 0 := by
    rcases bit_cases (v i d) with h₀|h₀ <;> simp [he,h₀]
  simp only [forward,backward,hh]
  rcases h with h|h
  · right; intro i hi j hj hz hj'
    by_contra hn
    exact (h _ hi _ hj hz hn) hj'
  left; intro i hi j hj hz hi'
  by_contra hn
  exact (h _ hi _ hj hz hn) hi'

theorem detectors (C : Finset I) (z : I → ℕ) (v : I → Mask D) (x : Mask D)
    (h : ∀ d, forward C z (fun i j => v i j ≠ 0) d ∨ backward C z (fun i j => v i j ≠ 0) d) :
    ∃ R : Finset D, R.card ≤ 2 ∧ ∀ i ∈ C, agrees R (v i) x → v i = x := by
  obtain ⟨A,ha,h₁⟩ := one_direction C z (fun i j => v i j ≠ x j)
  obtain ⟨B,hb,h₂⟩ := opposite_direction C z (fun i j => v i j ≠ x j)
  refine ⟨A ∪ B,(card_union_le ..).trans (by omega),?_⟩
  intro i hi he
  funext d
  by_contra hn
  rcases monotone_error C z v x d (h d) with he'|he'
  · exact h₁ _ hi (fun j hj hq => hq (he _ (mem_union_left B hj))) d he' hn
  exact h₂ _ hi (fun j hj hq => hq (he _ (mem_union_right A hj))) d he' hn

theorem combine [Fintype J] (P : J → Finset D → Prop) (n : ℕ)
    (h : ∀ j, ∃ R, R.card ≤ n ∧ P j R) :
    ∃ R, R.card ≤ Fintype.card J*n ∧ ∀ j, ∃ Q ⊆ R, P j Q := by
  choose f hf using h
  have hc := (card_biUnion_le (s:=(univ : Finset J)) (t:=f)).trans
    (sum_le_sum fun i _ => (hf i).1)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at hc
  exact ⟨_,hc,fun j => ⟨f j,fun _ he => mem_biUnion.mpr ⟨j,mem_univ _,he⟩,(hf j).2⟩⟩

end
end R67.Guard
