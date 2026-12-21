import Word3.ZeroExpand
import Mathlib.Tactic.FinCases

/-!
Magnitude bounds for the exact values, including partial sums over arbitrary
subsets and partial products of each term. Internal temporaries of a separate
bilinear-read implementation are outside the scope of these bounds.
-/

namespace Word3.Zero

variable {ι α β : Type*} {d j A B F G W : ℕ}

theorem sum_bound {s : Finset ι} {f : ι → ℤ} {C : ℕ}
    (h : ∀ i ∈ s, (f i).natAbs ≤ C) :
    (∑ i ∈ s, f i).natAbs ≤ s.card * C := by
  apply (Int.natAbs_sum_le _ _).trans
  simpa using Finset.sum_le_card_nsmul s (fun i => (f i).natAbs) C h

theorem prod_bound {s : Finset ι} {f : ι → ℤ} {C : ℕ}
    (h : ∀ i ∈ s, (f i).natAbs ≤ C) :
    (∏ i ∈ s, f i).natAbs ≤ C^s.card := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Int.natAbs_mul, Finset.card_cons, Nat.pow_succ']
    exact Nat.mul_le_mul (h _ (by simp)) (ih fun j hj => h _ (by simp [hj]))

theorem moment_bound {r : Finset ι} {s : ι → ℕ} {w : ι → ℤ}
    (hb : ∀ i ∈ r, s i ≤ B) (hw : ∀ i ∈ r, (w i).natAbs ≤ W) (j : ℕ) :
    (moment r s w j).natAbs ≤ r.card * (W * B^j) := by
  apply sum_bound
  intro i hi
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.mul_le_mul (hw i hi) (Nat.pow_le_pow_left (hb i hi) j)

theorem moment_prefix_bound {r : Finset ι} {s : ι → ℕ} {w : ι → ℤ}
    (hb : ∀ i ∈ r, s i ≤ B) (hw : ∀ i ∈ r, (w i).natAbs ≤ W)
    {m : ℕ → ℤ} {J : ℕ} (hm : ∀ l ≤ J, m l = moment r s w l)
    (hj : j ≤ J) : (m j).natAbs ≤ r.card * (W * (B+1)^J) := by
  rw [hm j hj]
  exact (moment_bound hb hw j).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (Nat.le_succ B) _).trans (Nat.pow_le_pow_right (by omega) hj))))

/-- Bounds each individual signed coefficient, digit, or square. -/
def atomBound (A : ℕ) : ℕ := 2 + 2*A + A*A

theorem atomBound_pos (A : ℕ) : 0 < atomBound A := by unfold atomBound; omega

def AtomSafe (f : ℤ → Fin 6 → ℤ) (A : ℕ) : Prop :=
  ∀ x : ℤ, x.natAbs ≤ A → ∀ t, (f x t).natAbs ≤ atomBound A

theorem xTerm_bound (A : ℕ) : AtomSafe xTerm A := by
  intro x hx t
  have h := Nat.mul_le_mul hx hx
  fin_cases t <;> simp [xTerm, atomBound, Int.natAbs_mul] <;> omega

theorem yTerm_bound (A : ℕ) : AtomSafe yTerm A := by
  intro y hy t
  have h := Nat.mul_le_mul hy hy
  fin_cases t <;> simp [yTerm, atomBound, Int.natAbs_mul] <;> omega

theorem zTerm_bound (A : ℕ) : AtomSafe zTerm A := by
  intro z hz t
  have h := Nat.mul_le_mul hz hz
  fin_cases t <;> simp [zTerm, atomBound, Int.natAbs_mul] <;> omega

theorem partial_factor_bound {f : ℤ → Fin 6 → ℤ} (hf : AtomSafe f A)
    {x : Digits d} (hx : ∀ l, (x l).natAbs ≤ A) (t : Term d j) (S : Finset (Fin j)) :
    (∏ k ∈ S, f (x (t k).1) (t k).2).natAbs ≤ atomBound A ^ j :=
  (prod_bound (C := atomBound A) (fun _ _ => hf _ (hx _) _)).trans <|
    Nat.pow_le_pow_right (atomBound_pos A) (by simpa using S.card_le_univ)

theorem factor_bound {f : ℤ → Fin 6 → ℤ} (hf : AtomSafe f A)
    {x : Digits d} (hx : ∀ l, (x l).natAbs ≤ A) (t : Term d j) :
    (factor f x t).natAbs ≤ atomBound A ^ j :=
  partial_factor_bound hf hx t Finset.univ

theorem source_bound {f : ℤ → Fin 6 → ℤ} (hf : AtomSafe f A)
    {x : Digits d} (hx : ∀ l, (x l).natAbs ≤ A) {w : ℤ} (hw : w.natAbs ≤ W)
    (t : Term d j) : (w * factor f x t).natAbs ≤ W * atomBound A ^ j := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hw (factor_bound hf hx t)

/-- Maximum magnitude of the sum on any subset of the original r records. -/
def readBound (A F G R j : ℕ) : ℕ :=
  R * ((F * atomBound A ^ j) * (G * atomBound A ^ j))

theorem read_bound {r : Finset (α × β)} {x : α → Digits d} {y : β → Digits d}
    {f : α → ℤ} {g : β → ℤ}
    (hx : ∀ i ∈ r, ∀ l, (x i.1 l).natAbs ≤ A)
    (hy : ∀ i ∈ r, ∀ l, (y i.2 l).natAbs ≤ A)
    (hf : ∀ i ∈ r, (f i.1).natAbs ≤ F) (hg : ∀ i ∈ r, (g i.2).natAbs ≤ G)
    (t : Term d j) :
    (expandedRead r x y f g j t).natAbs ≤ readBound A F G r.card j := by
  unfold expandedRead bilinear readBound
  apply sum_bound
  intro i hi
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (source_bound (xTerm_bound A) (hx i hi) (hf i hi) t)
    (source_bound (yTerm_bound A) (hy i hi) (hg i hi) t)

theorem partial_read_bound {r s : Finset (α × β)}
    {x : α → Digits d} {y : β → Digits d} {f : α → ℤ} {g : β → ℤ}
    (hx : ∀ i ∈ r, ∀ l, (x i.1 l).natAbs ≤ A)
    (hy : ∀ i ∈ r, ∀ l, (y i.2 l).natAbs ≤ A)
    (hf : ∀ i ∈ r, (f i.1).natAbs ≤ F) (hg : ∀ i ∈ r, (g i.2).natAbs ≤ G)
    (hs : s ⊆ r) (t : Term d j) :
    (expandedRead s x y f g j t).natAbs ≤ readBound A F G r.card j :=
  (read_bound (r := s) (fun i h => hx i (hs h)) (fun i h => hy i (hs h))
    (fun i h => hf i (hs h)) (fun i h => hg i (hs h)) t).trans
    (Nat.mul_le_mul_right _ (Finset.card_le_card hs))

def assemblyBound (d A F G R j : ℕ) : ℕ :=
  (6*d)^j * (readBound A F G R j * atomBound A ^ j)

theorem partial_assembly_bound {r : Finset (α × β)}
    {x : α → Digits d} {y : β → Digits d} {z : Digits d}
    {f : α → ℤ} {g : β → ℤ} {a : (l : ℕ) → Term d l → ℤ}
    (hx : ∀ i ∈ r, ∀ l, (x i.1 l).natAbs ≤ A)
    (hy : ∀ i ∈ r, ∀ l, (y i.2 l).natAbs ≤ A)
    (hz : ∀ l, (z l).natAbs ≤ A)
    (hf : ∀ i ∈ r, (f i.1).natAbs ≤ F) (hg : ∀ i ∈ r, (g i.2).natAbs ≤ G)
    (ha : ∀ t, a j t = expandedRead r x y f g j t) (S : Finset (Term d j)) :
    (∑ t ∈ S, a j t * factor zTerm z t).natAbs ≤ assemblyBound d A F G r.card j := by
  apply le_trans (b := S.card * (readBound A F G r.card j * atomBound A ^ j))
  · apply sum_bound
    intro t _
    rw [ha, Int.natAbs_mul]
    exact Nat.mul_le_mul (read_bound hx hy hf hg t) (factor_bound (zTerm_bound A) hz t)
  · exact Nat.mul_le_mul_right _ (S.card_le_univ.trans_eq (card_terms d j))

end Word3.Zero
