import Word3.StreamFrequency

/-!
Keep high labels within the compact digit alphabet. The repeated block
diagonal transform acts on only the indicated coordinates. No transpose
or padding to the auxiliary rank is needed for these changes of basis.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron Word3.Transform Word3.Banks Word3.Blocks
open scoped Classical

variable {H A B C D E S W X : Type} [Fintype H] [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype S] [Fintype W] [Fintype X]
    {d k R : ℕ}

def blockMatrix (k : ℕ) (M : C → A → ℤ) (z : Fin k → C) (x : Fin k → A) :=
  ∏ i, M (z i) (x i)

def tuple (x : (Pos d k → H) → (Pos d k → A) → (Pos d k → D) → ℤ)
    (j : Fin d → Fin k → L H A D) :=
  x (perm j).1 (perm j).2.1 (perm j).2.2

omit [Fintype H] [Fintype A] [Fintype D] in
theorem tuple_read (x : (Pos d k → H) → (Pos d k → A) → (Pos d k → D) → ℤ)
    (h : Pos d k → H) (a : Pos d k → A) (z : Pos d k → D) :
    tuple x (perm.symm (h,a,z)) = x h a z := by simp [tuple]

def diagonal [DecidableEq H] [DecidableEq A] (M : E → D → ℤ) (v : L H A E) (u : L H A D) :=
  if v.1 = u.1 ∧ v.2.1 = u.2.1 then M v.2.2 u.2.2 else 0

def coupled [DecidableEq B] (M : E → D → ℤ) (N : W → S → ℤ)
    (v : L B E W) (u : L B D S) :=
  if v.1 = u.1 then M v.2.1 u.2.1 * N v.2.2 u.2.2 else 0

theorem int_test_product {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p]
    (f : I → ℤ) :
    (∏ i, if p i then f i else 0) = if ∀ i, p i then ∏ i, f i else 0 := by
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

omit [Fintype H] [Fintype A] [Fintype D] [Fintype E] in
theorem diagonal_product [DecidableEq H] [DecidableEq A] (M : E → D → ℤ) (v : Fin d → Fin k → L H A E)
    (u : Fin d → Fin k → L H A D) :
    (∏ i, blockMatrix k (diagonal M) (v i) (u i)) =
    if (perm v).1 = (perm u).1 ∧ (perm v).2.1 = (perm u).2.1 then
      ∏ j : Pos d k, M ((perm v).2.2 j) ((perm u).2.2 j)
    else 0 := by
  have he : (∏ i, blockMatrix k (diagonal M) (v i) (u i)) =
      ∏ j : Pos d k, diagonal M (v j.1 j.2) (u j.1 j.2) := by
    rw [Fintype.prod_prod_type]; rfl
  rw [he]
  simp only [diagonal, int_test_product, forall_and, funext_iff]
  rfl

omit [Fintype B] [Fintype D] [Fintype E] [Fintype S] [Fintype W] in
theorem coupled_product [DecidableEq B] (M : E → D → ℤ) (N : W → S → ℤ) (v : Fin d → Fin k → L B E W)
    (u : Fin d → Fin k → L B D S) :
    (∏ i, blockMatrix k (coupled M N) (v i) (u i)) =
    if (perm v).1 = (perm u).1 then
      (∏ j : Pos d k, M ((perm v).2.1 j) ((perm u).2.1 j)) *
        ∏ j : Pos d k, N ((perm v).2.2 j) ((perm u).2.2 j)
    else 0 := by
  have he : (∏ i, blockMatrix k (coupled M N) (v i) (u i)) =
      ∏ j : Pos d k, coupled M N (v j.1 j.2) (u j.1 j.2) := by
    rw [Fintype.prod_prod_type]; rfl
  rw [he]
  simp only [coupled, int_test_product, funext_iff, Finset.prod_mul_distrib]
  rfl

omit [Fintype E] in
theorem diagonal_sum [DecidableEq H] [DecidableEq A] (M : E → D → ℤ)
    (x : (Pos d k → H) → (Pos d k → A) → (Pos d k → D) → ℤ)
    (v : Fin d → Fin k → L H A E) :
    axisSum (blockMatrix k (diagonal M)) (tuple x) v =
      ∑ i, x (perm v).1 (perm v).2.1 i * ∏ j, M ((perm v).2.2 j) (i j) := by
  let f (u : L (Pos d k → H) (Pos d k → A) (Pos d k → D)) :=
    x u.1 u.2.1 u.2.2 * (if (perm v).1 = u.1 ∧ (perm v).2.1 = u.2.1 then
      ∏ j, M ((perm v).2.2 j) (u.2.2 j) else 0)
  have h : axisSum (blockMatrix k (diagonal M)) (tuple x) v = ∑ u, f u := by
    apply Fintype.sum_equiv perm
    intro u
    rw [diagonal_product]
    rfl
  rw [h]
  simp [f,Fintype.sum_prod_type, mul_ite, ite_and, Finset.sum_ite_irrel]

omit [Fintype E] [Fintype W] in
theorem coupled_sum [DecidableEq B] (M : E → D → ℤ) (N : W → S → ℤ)
    (x : (Pos d k → B) → (Pos d k → D) → (Pos d k → S) → ℤ)
    (v : Fin d → Fin k → L B E W) :
    axisSum (blockMatrix k (coupled M N)) (tuple x) v =
      ∑ i, ∑ j, x (perm v).1 i j * ((∏ u, M ((perm v).2.1 u) (i u)) *
        ∏ u, N ((perm v).2.2 u) (j u)) := by
  let f (u : L (Pos d k → B) (Pos d k → D) (Pos d k → S)) :=
    x u.1 u.2.1 u.2.2 * (if (perm v).1 = u.1 then
      (∏ j, M ((perm v).2.1 j) (u.2.1 j)) * ∏ j, N ((perm v).2.2 j) (u.2.2 j) else 0)
  have h : axisSum (blockMatrix k (coupled M N)) (tuple x) v = ∑ u, f u := by
    apply Fintype.sum_equiv perm
    intro u
    rw [coupled_product]
    rfl
  rw [h]
  simp [f, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_irrel]

variable [DecidableEq D] [DecidableEq S] [DecidableEq H] [DecidableEq E] [DecidableEq W]
  {plus : D → D → D} {merge : S → S → S} {K : Kernel D E plus} {Q : Kernel S W merge}

/-- The right input after equality-key aggregation, before either transform. -/
def pooled (y : Frequency.Two d k B X D) (p : X → Pos d k → S)
    (b : Pos d k → B) (u : Pos d k → D) (s : Pos d k → S) :=
  ∑ i, if p i = s then y b i u else 0

omit [DecidableEq E] in
theorem first_eq [DecidableEq A] (M : Map K) (x : Frequency.One d k H A D) :
    axisSum (blockMatrix k (diagonal M.front)) (tuple x) = Frequency.first M x := by
  funext v
  rw [diagonal_sum]
  rfl

omit [DecidableEq E] [DecidableEq W] in
theorem second_eq [DecidableEq B] (M : Map K) (Qm : Map Q) (y : Frequency.Two d k B X D)
    (p : X → Pos d k → S) :
    axisSum (blockMatrix k (coupled M.front Qm.front)) (tuple (pooled y p)) =
      Frequency.second M Qm y p := by
  funext v
  rw [coupled_sum]
  unfold pooled Frequency.second pool fwd
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Map.axes]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype S] [DecidableEq E] [DecidableEq W] in
theorem lower_eq [DecidableEq C] (P : SquareOf H E W A C B k R) (M : Map K) (Qm : Map Q)
    (x : Frequency.One d k H A D) (y : Frequency.Two d k B X D) (p : X → Pos d k → S) :
    axisSum (blockMatrix k (diagonal Qm.back))
      (squareValue P (Frequency.first M x) (Frequency.second M Qm y p)) =
      tuple (Frequency.lower P M Qm x y p) := by
  have he : squareValue P (Frequency.first M x) (Frequency.second M Qm y p) =
      tuple (Frequency.atFreq P M Qm x y p) := by
    funext j
    unfold tuple Frequency.atFreq
    rw [show ((perm j).1, (perm j).2.1, (perm j).2.2) = perm j by rfl, Equiv.symm_apply_apply]
    rfl
  rw [he]
  funext v
  rw [diagonal_sum]
  rfl

end Word3.Stream
