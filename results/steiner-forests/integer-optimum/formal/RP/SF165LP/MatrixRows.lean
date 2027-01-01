import RP.SF165LP.MatrixDefs

/-! Semantics of each explicit group of rows. Only observed signatures
have columns. The refund is identically zero off this set. -/
namespace R65.Journal
noncomputable section
open R67 R67.Matrix R67.Matrix.Form Finset
open scoped Classical

theorem edgeGate_eq {E D : Type} [Fintype E] [QCode E] (σ : Key E D → Key E D)
    {z : Values E D} :
    holds (edgeGate E D σ) z ↔ ∀ e, edges (z ∘ σ) e ≤ edges z e := by
  rw [edgeGate,every]
  simp [holds,edges]

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [DecidableEq D]
  [QCode V] [QCode E] [QCode D]
  (g : Net V E D) (a : R67.Front E D) (av : Finset E → ℚ) (es : List E)
  {P : Finset E} {z : Values E D} {n : ℕ}

omit [DecidableEq D] [QCode V] [QCode E] in
theorem caps_eq :
    holds (caps g es P) z ↔ fits g es P (refund g es P z) := by
  rw [caps,every,fits]
  simp only [holds,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    eval_constant,eval_var]
  constructor
  · intro h i
    by_cases hi : i ∈ observed g es P
    · rw [refund,ite_eq_left hi]
      exact h _ hi
    rw [refund,ite_eq_right hi]
    exact ⟨le_rfl,mul_nonneg Sale.ref_pos.le (g.public_nn _ _ _)⟩
  intro h i hi
  simpa only [refund,ite_eq_left hi] using h i

omit [DecidableEq D] [QCode V] in
theorem charges_eq :
    holds (charges g a av es P) z ↔
      pricesOK g a av es P (g.value (edges z)) (z .top) (refund g es P z) := by
  simp only [charges,holds,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,eval_constant,eval_var,eval_times,eval_plus,eval_shift,earnings_eq,
    total_eq,pricesOK,sub_eq_add_neg,neg_mul]
  rfl

omit [DecidableEq D] [QCode V] [QCode E] in
theorem claimForm_eq (P : Finset E) (t : Sale.Slot) (z : Values E D) :
    (claimForm g a es P t).eval z =
      ∑ i ∈ (invoice g a es P t).claim, refund g es P z i := by
  rw [claimForm,eval_sum]
  simp only [refund,one_mul,sum_ite_mem]

omit [DecidableEq D] [QCode V] in
theorem across_eq (t : Sale.Slot) :
    holds (across g a es P t) z ↔
      (∀ e, edges (z ∘ emb t) e ≤ edges z e) ∧
      g.value (edges (z ∘ emb t)) +
        (∑ i ∈ (invoice g a es P t).claim, refund g es P z i) ≤ g.value (edges z) := by
  dsimp only [across]
  rw [both,edgeGate_eq]
  simp only [holds,List.mem_singleton,forall_eq,eval_plus,eval_rename,claimForm_eq,total_eq]
  rfl

omit [DecidableEq D] in
theorem tree_step :
    holds (tree g a av es (n+1) P) z ↔
      Valid g P (edges z) (flows z) ∧
      (¬g.serves P →
        fits g es P (refund g es P z) ∧
        pricesOK g a av es P (g.value (edges z)) (z .top) (refund g es P z) ∧
        ∀ t : Sale.Slot, (∀ e, edges (z ∘ emb t) e ≤ edges z e) ∧
          g.value (edges (z ∘ emb t)) +
            (∑ i ∈ (invoice g a es P t).claim,refund g es P z i) ≤ g.value (edges z) ∧
          holds (tree g a av es n (nextP g a es P t)) (z ∘ emb t)) := by
  rw [tree]
  by_cases h : g.serves P
  · simp [h,supports_eq]
  simp only [h,ite_false,not_false_eq_true,both,every,mem_univ,true_implies,supports_eq,
    caps_eq,charges_eq,across_eq,rename_ok,and_assoc]

omit [DecidableEq D] in
theorem matrix_rows :
    holds (matrix g a av es n).rows z ↔
      (∀ e, original z e ≤ 1) ∧ (∀ e, edges z e ≤ original z e) ∧
      Valid g ∅ (edges z) (flows z) ∧ (g.possible →
        (∀ e,edges (z ∘ R67.Matrix.Id.child zeroCode) e ≤ edges z e) ∧
        holds (tree g a av es n g.free) (z ∘ R67.Matrix.Id.child zeroCode)) := by
  dsimp only [matrix]
  by_cases h : g.possible
  · simp only [h,ite_true,true_implies,both,root_eq,supports_eq,edgeGate_eq,rename_ok,and_assoc]
  simp [h,both,root_eq,supports_eq,and_assoc]

end
end R65.Journal
