import OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile.Pairing

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Direct summands on different alphabets. Each site can recover
the index, and all sites must agree on nonzero coefficients. -/
variable {S K J : Type} [Fintype S] [Nonempty S] [Field K]

theorem raw_left (A B : Raw K S) (x : ∀ s, A.leg s) :
    (A+B).coeff (fun s => Sum.inl (x s)) = A.coeff x := by
  let s : S := Classical.arbitrary S
  change (∑ i : A.term ⊕ B.term, ∏ k, (A+B).factor i k (Sum.inl (x k))) = _
  rw [Fintype.sum_sum_type]
  have hz (j : B.term) : (∏ k, (A+B).factor (Sum.inr j) k (Sum.inl (x k))) = 0 :=
    prod_eq_zero (mem_univ s) rfl
  simp only [hz,sum_const_zero,add_zero]
  rfl

theorem raw_right (A B : Raw K S) (x : ∀ s, B.leg s) :
    (A+B).coeff (fun s => Sum.inr (x s)) = B.coeff x := by
  let s : S := Classical.arbitrary S
  change (∑ i : A.term ⊕ B.term, ∏ k, (A+B).factor i k (Sum.inr (x k))) = _
  rw [Fintype.sum_sum_type]
  have hz (j : A.term) : (∏ k, (A+B).factor (Sum.inl j) k (Sum.inr (x k))) = 0 :=
    prod_eq_zero (mem_univ s) rfl
  simp only [hz,sum_const_zero,zero_add]
  rfl

omit [Nonempty S] in
theorem raw_mix (A B : Raw K S) (x : ∀ s, A.leg s ⊕ B.leg s)
    (i j : S) (a : A.leg i) (b : B.leg j) (hi : x i = Sum.inl a)
    (hj : x j = Sum.inr b) : (A+B).coeff x = 0 := by
  change (∑ u : A.term ⊕ B.term, ∏ s, (A+B).factor u s (x s)) = 0
  apply sum_eq_zero
  rintro (u | u) _
  · apply prod_eq_zero (mem_univ j)
    rw [hj]
    rfl
  apply prod_eq_zero (mem_univ i)
  rw [hi]
  rfl

variable {W : S → Type} [∀ s, Fintype (W s)]

def subleg (label : ∀ s, W s → J) (U : Finset J) (s : S) :=
  {x : W s // label s x ∈ U}

instance subfinite (label : ∀ s, W s → J) (U : Finset J) (s : S) :
    Fintype (subleg label U s) := by unfold subleg;infer_instance

def sub (label : ∀ s, W s → J) (U : Finset J) (v : (∀ s, W s) → K) :=
  Raw.ofTable (subleg label U) (fun x => v (fun s => (x s).val))

theorem block_insert (A : Raw K S) (v : (∀ s, W s) → K) (label : ∀ s, W s → J)
    (agree : ∀ x, v x ≠ 0 → ∀ i j, label i (x i) = label j (x j))
    (j : J) (U : Finset J) (hj : j ∉ U)
    (e : ∀ i, A.leg i → W i) (he : ∀ i x, label i (e i x) = j)
    (ha : ∀ x, A.coeff x = v (fun i => e i (x i))) :
    Tensor.ofRaw A + Tensor.ofRaw (sub label U v) ≤ Tensor.ofRaw (sub label (insert j U) v) := by
  let B := sub label U v
  let w (i : S) : A.leg i ⊕ B.leg i → subleg label (insert j U) i :=
    Sum.elim (fun a => ⟨e i a,mem_insert.mpr (.inl (he i a))⟩)
      (fun b : subleg label U i => ⟨b.val,mem_insert.mpr (.inr b.2)⟩)
  refine Raw.Restricts.pullback w ?_
  intro x
  change (∀ i, A.leg i ⊕ B.leg i) at x
  change (A+B).coeff x = Raw.coeff (Raw.ofTable _ _) _
  rw [Raw.coeff_ofTable]
  by_cases l : ∀ i, ∃ a, x i = Sum.inl a
  · choose a h using l
    rw [funext h, raw_left]
    exact ha a
  by_cases r : ∀ i, ∃ b, x i = Sum.inr b
  · choose b h using r
    rw [funext h, raw_right]
    exact Raw.coeff_ofTable (subleg label U) _ b
  push Not at l r
  obtain ⟨k,hk⟩ := l
  obtain ⟨i,hi⟩ := r
  obtain ⟨a,ea⟩ : ∃ a, x i = Sum.inl a := by
    cases z : x i with
    | inl a => exact ⟨a,rfl⟩
    | inr b => exact False.elim (hi b z)
  obtain ⟨b,eb⟩ : ∃ b, x k = Sum.inr b := by
    cases z : x k with
    | inl a => exact False.elim (hk a z)
    | inr b => exact ⟨b,rfl⟩
  rw [raw_mix A B x i k a b ea eb]
  symm
  by_contra hh
  have p := agree (fun i => (w i (x i)).val) hh i k
  rw [ea,eb] at p
  change label i (e i a) = label k (b : subleg label U k).val at p
  rw [he] at p
  exact hj (p.symm ▸ (b : subleg label U k).2)

theorem blocks (A : J → Raw K S) (v : (∀ s, W s) → K) (label : ∀ s, W s → J)
    (agree : ∀ x, v x ≠ 0 → ∀ i j, label i (x i) = label j (x j))
    (e : ∀ j i, (A j).leg i → W i) (he : ∀ j i x, label i (e j i x) = j)
    (ha : ∀ j x, (A j).coeff x = v (fun i => e j i (x i))) (U : Finset J) :
    ∑ j ∈ U, Tensor.ofRaw (A j) ≤ Profile.array v := by
  have ind : ∑ j ∈ U, Tensor.ofRaw (A j) ≤ Tensor.ofRaw (sub label U v) := by
    induction U using Finset.induction_on with
    | empty => rw [sum_empty];exact Tensor.zero_le _
    | @insert j U hj ih =>
      rw [sum_insert hj,add_comm]
      exact (Tensor.add_le_add_right _ _ _ ih).trans (by
        rw [add_comm]
        exact block_insert _ v label agree j U hj (e j) (he j) (ha j))
  apply ind.trans
  exact Raw.Restricts.pullback (fun i (u : subleg label U i) => u.val)
    (fun x => (Raw.coeff_ofTable _ _ x).trans (Raw.coeff_ofTable _ _ _).symm)

end BOne.Filtration
