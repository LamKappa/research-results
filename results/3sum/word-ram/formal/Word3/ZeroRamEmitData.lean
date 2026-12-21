import Word3.ZeroRamGather

/-!
Generator for one whole row of coefficients. A stride-two destination lets
it fill the empty word after each readout, preserving the readout and headers.
The same ordering is available for source-weight preparation.
-/

namespace Word3.Zero.Low.Emit

open Word3.Ram Factor

variable {d j b p H dat S L A a : ℕ} {m n z : Store} {x : Digits d}

def values (side : Side) (x : Digits d) (w : ℤ) (j : ℕ) :=
  (terms d j).map fun t => w * factor (component side) x t

def tags (side : Side) (x : Digits d) (w : ℤ) (j : ℕ) (i : Fin d) (ks : List (Fin 6)) :=
  ks.flatMap fun q => values side x (w * component side (x i) q) j

def rows (side : Side) (x : Digits d) (w : ℤ) (j : ℕ) (is : List (Fin d)) :=
  is.flatMap fun i => tags side x w j i (List.finRange 6)

theorem values_length (side : Side) (x : Digits d) (w : ℤ) (j : ℕ) :
    (values side x w j).length = (6*d)^j := by simp [values, terms_length]

theorem values_zero (side : Side) (x : Digits d) (w : ℤ) :
    values side x w 0 = [w] := by simp [values, terms, factor]

theorem values_succ (side : Side) (x : Digits d) (w : ℤ) (j : ℕ) :
    values side x w (j+1) = rows side x w j (List.finRange d) := by
  simp only [values, rows, tags, terms, atoms, List.map_flatMap, List.flatMap_assoc,
    List.flatMap_map, List.map_map, Function.comp_def]
  congr 1
  funext i
  congr 1
  funext k
  congr 1
  funext t
  simp [factor, Fin.prod_univ_succ, mul_assoc]

def Filled (m : Store) (a : ℕ) : List ℤ → Prop
  | [] => True
  | w :: ws => m a = w ∧ Filled m (a+2) ws

theorem Filled.move {xs : List ℤ} (h : Filled m a xs)
    (he : ∀ i, a ≤ i → i < a+2*xs.length → n i = m i) : Filled n a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨h₁, h₂⟩ := h
    rw [List.length_cons] at he
    exact ⟨(he a le_rfl (by omega)).trans h₁, ih h₂ (fun i hi hj => he i (by omega) (by omega))⟩

theorem Filled.append {xs ys : List ℤ} (h : Filled m a xs)
    (h' : Filled m (a+2*xs.length) ys) : Filled m a (xs ++ ys) := by
  induction xs generalizing a with
  | nil => exact h'
  | cons w ws ih =>
    obtain ⟨h₁, h₂⟩ := h
    rw [List.length_cons, show a+2*(ws.length+1) = a+2+2*ws.length by omega] at h'
    exact ⟨h₁, ih h₂ h'⟩

/-- b contains d, b+1 points to the digit array, b+2 and b+3 hold the two
    increments. b+4 is the destination cursor. p holds the current product. -/
structure Environment (b dat : ℕ) (x : Digits d) (m : Store) : Prop where
  dim : m b = (d : ℤ)
  src : m (b+1) = (dat : ℤ)
  one : m (b+2) = 1
  two : m (b+3) = 2
  digits : ∀ i, m (dat+i.val) = x i

structure Change (b p H a : ℕ) (xs : List ℤ) (m n : Store) : Prop where
  cursor : n (b+4) = ((a+2*xs.length : ℕ) : ℤ)
  result : Filled n a xs
  low : ∀ i ≤ p, i ≠ b+4 → n i = m i
  high : ∀ i ≥ H, i < a ∨ a+2*xs.length ≤ i ∨ i%2 ≠ a%2 → n i = m i

variable {xs ys : List ℤ}

theorem Change.id (hc : m (b+4) = (a : ℤ)) : Change b p H a [] m m :=
  ⟨hc, trivial, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Change.append (h : Change b p H a xs m n)
    (h' : Change b p H (a+2*xs.length) ys n z) (ha : H ≤ a) :
    Change b p H a (xs ++ ys) m z := by
  constructor
  · rw [h'.cursor, List.length_append,
      show a+2*(xs.length+ys.length) = a+2*xs.length+2*ys.length by omega]
  · exact (h.result.move (fun i hi hi' => h'.high i (by omega) (.inl hi'))).append h'.result
  · exact fun i hi hne => (h'.low i hi hne).trans (h.low i hi hne)
  · intro i hi hj
    rw [List.length_append] at hj
    exact (h'.high i hi (by omega)).trans (h.high i hi (by omega))

theorem Change.environment (h : Change b p H a xs m n) (he : Environment b dat x m)
    (hb : b+4 < p) (ha : H ≤ a) (hsep : a+2*xs.length ≤ dat) : Environment b dat x n := by
  exact ⟨(h.low b (by omega) (by omega)).trans he.dim,
    (h.low _ (by omega) (by omega)).trans he.src,
    (h.low _ (by omega) (by omega)).trans he.one,
    (h.low _ (by omega) (by omega)).trans he.two, fun i =>
      (h.high _ (by omega) (.inr (.inl (by omega)))).trans (he.digits i)⟩

theorem Change.before {m' : Store} (h : Change b p H a xs m' n)
    (hl : ∀ i ≤ p, i ≠ b+4 → m' i = m i) (hh : ∀ i ≥ H, m' i = m i) :
    Change b p H a xs m n :=
  ⟨h.cursor, h.result, fun i hi hj => (h.low i hi hj).trans (hl i hi hj),
    fun i hi hj => (h.high i hi hj).trans (hh i hi)⟩

theorem Change.shrink {q : ℕ} (h : Change b p H a xs m n) (hle : q ≤ p) :
    Change b q H a xs m n :=
  ⟨h.cursor, h.result, fun i hi hj => h.low i (by omega) hj, h.high⟩

theorem Environment.move (he : Environment b dat x m) (hb : b+4 < p)
    (hdat : H ≤ dat) (hl : ∀ i ≤ p, n i = m i) (hh : ∀ i ≥ H, n i = m i) :
    Environment b dat x n := by
  exact ⟨(hl _ (by omega)).trans he.dim, (hl _ (by omega)).trans he.src,
    (hl _ (by omega)).trans he.one, (hl _ (by omega)).trans he.two,
    fun i => (hh _ (by omega)).trans (he.digits i)⟩

end Word3.Zero.Low.Emit
