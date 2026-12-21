import Word3.ZeroRamEmitLoop

/-!
The raw packet contains row lengths, readouts, and zero placeholders only.
The target digit table occupies a separate region. A row command writes
the corresponding target factors without changing its header or readouts.
-/

namespace Word3.Zero.Low.Emit

open Word3.Ram Factor Packet

variable {d j b p H dat S L A a R J : ℕ} {m n z : Store} {x : Digits d} {I : Store}

def raw (xs : List ℤ) := xs.flatMap fun v => [v, 0]

def tape (rs : Rows) := rs.flatMap fun xs => (xs.length : ℤ) :: raw xs

def degrees (K : ℕ) :=
  List.range (2*K+1) ++ (List.range (K+1) ++ List.range (K+1))

def aligned (d J : ℕ) (js : List ℕ) (rs : Rows) :=
  List.Forall₂ (fun j (u : List ℤ) => u.length = (6*d)^j ∧ j ≤ J) js rs

def withCoeffs (x : Digits d) (js : List ℕ) (rs : Rows) : List Row :=
  List.zipWith (column x) js rs

theorem raw_length (u : List ℤ) : (raw u).length = 2*u.length := by
  induction u with
  | nil => rfl
  | cons v u ih =>
    change (v :: 0 :: raw u).length = _
    simp only [List.length_cons, ih]
    omega

theorem tape_cons (u : List ℤ) (rs : Rows) :
    tape (u :: rs) = (u.length : ℤ) :: (raw u ++ tape rs) := rfl

theorem tape_length (rs : Rows) : (tape rs).length = rs.length + 2*rowsSize rs := by
  induction rs with
  | nil => rfl
  | cons u rs ih =>
    rw [tape_cons, List.length_cons, List.length_append, raw_length, ih]
    simp only [rowsSize, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem aligned.append {ks ls : List ℕ} {us vs : Rows}
    (h : aligned d J ks us) (h' : aligned d J ls vs) :
    aligned d J (ks ++ ls) (us ++ vs) := by
  induction h with
  | nil => exact h'
  | cons ht _ ih => exact List.Forall₂.cons ht ih

theorem aligned_spec {k : ℕ} (hk : k ≤ J) (f : (j : ℕ) → Term d j → ℤ) :
    aligned d J (List.range (k+1)) (rowsSpec k f) := by
  apply List.forall₂_iff_get.mpr
  constructor
  · simp [rowsSpec]
  · intro i hi _
    have hi' : i < k+1 := by simpa using hi
    simp only [List.get_eq_getElem, rowsSpec, List.getElem_map, List.getElem_range, rowSpec,
      List.length_map, terms_length]
    exact ⟨trivial, by omega⟩

theorem coeffs_append {ks ls : List ℕ} {us vs : Rows} (h : ks.length = us.length) :
    withCoeffs x (ks ++ ls) (us ++ vs) = withCoeffs x ks us ++ withCoeffs x ls vs := by
  induction ks generalizing us with
  | nil => cases us <;> simp_all [withCoeffs]
  | cons k ks ih =>
    cases us with
    | nil => simp at h
    | cons u us =>
      change column x k u :: withCoeffs x (ks ++ ls) (us ++ vs) =
        column x k u :: (withCoeffs x ks us ++ withCoeffs x ls vs)
      rw [ih (Nat.succ.inj h)]

theorem coeffs_spec {k : ℕ} (f : (j : ℕ) → Term d j → ℤ) :
    withCoeffs x (List.range (k+1)) (rowsSpec k f) = columns k x (rowsSpec k f) := by
  simp only [withCoeffs, rowsSpec, columns, List.zipWith_map_right, List.zipWith_self]
  apply List.map_congr_left
  intro i hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (List.mem_range.mp hi),
    Option.map_some, Option.getD_some]

theorem zip_parts {α : Type} (f : α → ℤ) (xs : List α) (us : List ℤ)
    (h : xs.length = us.length) :
    let r := List.zipWith (fun x a => (a, f x)) xs us
    r.map Prod.fst = us ∧ r.map Prod.snd = xs.map f := by
  induction xs generalizing us with
  | nil => cases us <;> simp_all
  | cons x xs ih =>
    cases us with
    | nil => simp at h
    | cons a us =>
      obtain ⟨h₁, h₂⟩ := ih us (Nat.succ.inj h)
      simp only [List.zipWith_cons_cons, List.map_cons, h₁, h₂, and_self]

theorem column_parts {u : List ℤ} (hu : u.length = (6*d)^j) :
    (column x j u).map Prod.fst = u ∧
    (column x j u).map Prod.snd = values .target x 1 j := by
  have hh := zip_parts (fun t => evalFactor zTerm x t) (terms d j) u
    ((terms_length d j).trans hu.symm)
  simpa [column, values, component, evalFactor_eq] using hh

theorem restore {u : Row} (ht : Has m a (raw (u.map Prod.fst)))
    (hf : Filled n (a+1) (u.map Prod.snd))
    (he : ∀ k, a ≤ k → k%2 = a%2 → n k = m k) :
    Has n a (data u) := by
  induction u generalizing a with
  | nil => trivial
  | cons q u ih =>
    obtain ⟨h₁, _, htail⟩ := ht
    obtain ⟨h₂, hf'⟩ := hf
    exact ⟨(he a le_rfl rfl).trans h₁, h₂,
      ih htail hf' (fun k hk hj => he _ (by omega) (by omega))⟩

theorem row_filled {u : List ℤ} (hu : u.length = (6*d)^j)
    (hraw : Has m a ((u.length : ℤ) :: raw u)) (ha : H ≤ a)
    (h : Change b p H (a+2) (values .target x 1 j) m n) :
    Has n a (((column x j u).length : ℤ) :: data (column x j u)) := by
  obtain ⟨hhead, htail⟩ := hraw
  obtain ⟨h₁, h₂⟩ := column_parts (x := x) hu
  have hlen := congrArg List.length h₁
  rw [List.length_map] at hlen
  refine ⟨(h.high a ha (.inl (by omega))).trans (hhead.trans (by rw [hlen])), ?_⟩
  apply restore (m := m)
  · rwa [h₁]
  · rw [h₂]
    exact h.result
  · intro k hk hj
    exact h.high _ (by omega) (.inr (.inr (by omega)))

theorem has_concat {us vs : List ℤ} (hu : Has m a us) (hv : Has m (a+us.length) vs) :
    Has m a (us ++ vs) := by
  induction us generalizing a with
  | nil => exact hv
  | cons u us ih =>
    obtain ⟨h, h'⟩ := hu
    rw [List.length_cons, show a+(us.length+1) = a+1+us.length by omega] at hv
    exact ⟨h, ih h' hv⟩

theorem has_before {us : List ℤ} (hu : Has m a us)
    (he : ∀ i, a ≤ i → i < a+us.length → n i = m i) : Has n a us := by
  induction us generalizing a with
  | nil => trivial
  | cons u us ih =>
    obtain ⟨h, h'⟩ := hu
    rw [List.length_cons] at he
    exact ⟨(he a le_rfl (by omega)).trans h, ih h' (fun i hi hj => he i (by omega) (by omega))⟩

end Word3.Zero.Low.Emit
