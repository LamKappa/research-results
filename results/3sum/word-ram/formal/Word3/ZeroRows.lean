import Word3.ZeroSearch

/-!
Deterministic finite inputs to the terminal cell procedure. A row lists signed
readouts in the order of the explicit term enumeration. Row j has (6d)^j entries.
Rows are consumed only through the required orders. The moment arrays are formed
once, so no repeated query of the upstream bilinear computation is hidden in a
polynomial evaluation.
-/

namespace Word3.Zero

variable {d j J K : ℕ} {α β : Type*}

def atoms (d : ℕ) : List (Atom d) :=
  (List.finRange d).flatMap fun i => (List.finRange 6).map (i, ·)

def terms (d : ℕ) : (j : ℕ) → List (Term d j)
  | 0 => [fun k => Fin.elim0 k]
  | j+1 =>
      let rest := terms d j
      (atoms d).flatMap (fun a => rest.map (fun t => Fin.cons a t))

private theorem flat_size {α β : Type} (xs : List α) (f : α → List β) (n : ℕ)
    (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, h, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem atoms_length (d : ℕ) : (atoms d).length = 6*d := by
  unfold atoms
  exact (flat_size _ _ 6 (by intro; simp)).trans (by simp [Nat.mul_comm])

theorem atoms_mem (a : Atom d) : a ∈ atoms d := by
  exact List.mem_flatMap.mpr ⟨a.1, List.mem_finRange _, List.mem_map.mpr
    ⟨a.2, List.mem_finRange _, rfl⟩⟩

theorem terms_length (d j : ℕ) : (terms d j).length = (6*d)^j := by
  induction j with
  | zero => simp [terms]
  | succ j ih =>
    rw [terms]
    exact (flat_size _ _ ((6*d)^j) (fun _ => (List.length_map _).trans ih)).trans
      (by rw [atoms_length, Nat.pow_succ'])

theorem terms_mem (t : Term d j) : t ∈ terms d j := by
  induction j with
  | zero =>
    apply List.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  | succ j ih =>
    rw [terms]
    exact List.mem_flatMap.mpr ⟨t 0, atoms_mem _, List.mem_map.mpr
      ⟨Fin.tail t, ih _, Fin.cons_self_tail t⟩⟩

theorem terms_univ (d j : ℕ) : (terms d j).toFinset = Finset.univ :=
  Finset.eq_univ_of_forall fun t => List.mem_toFinset.mpr (terms_mem t)

theorem terms_nodup (d j : ℕ) : (terms d j).Nodup := by
  have he : (terms d j).toFinset.card = (terms d j).length := by
    rw [terms_univ, Finset.card_univ, card_terms, terms_length]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (terms d j : Multiset (Term d j)))).mp he

/-- Local coefficient computation in the j explicit coordinates of one term. -/
def evalFactor (f : ℤ → Fin 6 → ℤ) (a : Digits d) (t : Term d j) : ℤ :=
  (List.ofFn fun k => f (a (t k).1) (t k).2).prod

theorem evalFactor_eq (f : ℤ → Fin 6 → ℤ) (a : Digits d) (t : Term d j) :
    evalFactor f a t = factor f a t := List.prod_ofFn

def assign (f : ℤ → Fin 6 → ℤ) (a : Digits d) (w : ℤ) (t : Term d j) : ℤ :=
  w * evalFactor f a t

theorem assign_bilinear (r : Finset (α × β)) (x : α → Digits d) (y : β → Digits d)
    (f : α → ℤ) (g : β → ℤ) (t : Term d j) :
    bilinear r (fun i => assign xTerm (x i) (f i) t) (fun i => assign yTerm (y i) (g i) t) =
      expandedRead r x y f g j t := by
  simp only [expandedRead, assign, evalFactor_eq]

abbrev Rows := List (List ℤ)

def rowSpec (a : (j : ℕ) → Term d j → ℤ) (j : ℕ) : List ℤ :=
  (terms d j).map (a j)

def rowsSpec (J : ℕ) (a : (j : ℕ) → Term d j → ℤ) : Rows :=
  (List.range (J+1)).map (rowSpec a)

def rowsSize (rs : Rows) : ℕ := (rs.map List.length).sum

def queries (d J : ℕ) : ℕ := ((List.range (J+1)).map (fun j => (6*d)^j)).sum

theorem rowsSize_eq (a : (j : ℕ) → Term d j → ℤ) (J : ℕ) :
    rowsSize (rowsSpec J a) = queries d J := by
  simp [rowsSize, rowsSpec, queries, Function.comp_def, rowSpec, terms_length]

theorem queries_bound (d J : ℕ) : queries d J ≤ (J+1)*(6*d+1)^J := by
  have h := List.sum_le_length_nsmul
    ((List.range (J+1)).map (fun j => (6*d)^j)) ((6*d+1)^J) (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact (Nat.pow_le_pow_left (Nat.le_succ _) j).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (List.mem_range.mp hj))))
  simpa [queries] using h

theorem triple_queries_bound (d K : ℕ) :
    queries d (2*K) + queries d K + queries d K ≤
      (4*K+3)*(6*d+1)^(2*K) := by
  have h := queries_bound d (2*K)
  have h' := (queries_bound d K).trans (Nat.mul_le_mul_left (K+1)
    (Nat.pow_le_pow_right (by omega) (show K ≤ 2*K by omega)))
  rw [show 4*K+3 = (2*K+1) + (K+1) + (K+1) by omega, Nat.add_mul, Nat.add_mul]
  omega

/-- The target side consumes each entry of a row once, multiplying before summing. -/
def evalRow (z : Digits d) (j : ℕ) (row : List ℤ) : ℤ :=
  (List.zipWith (fun t a => a * evalFactor zTerm z t) (terms d j) row).sum

def table (J : ℕ) (z : Digits d) (rs : Rows) : List ℤ :=
  (List.range (J+1)).map (fun j => evalRow z j (rs.getD j []))

def lookup (xs : List ℤ) (i : ℕ) : ℤ := xs.getD i 0

theorem table_length (J : ℕ) (z : Digits d) (rs : Rows) :
    (table J z rs).length = J+1 := by simp [table]

theorem evalRow_eq (z : Digits d) (a : (j : ℕ) → Term d j → ℤ) (j : ℕ) :
    evalRow z j (rowSpec a j) = assemble z a j := by
  unfold evalRow rowSpec assemble
  rw [List.zipWith_map_right, List.zipWith_self, ← List.sum_toFinset _ (terms_nodup d j),
    terms_univ]
  simp only [evalFactor_eq]

theorem table_lookup {z : Digits d} {a : (j : ℕ) → Term d j → ℤ} (hj : j ≤ J) :
    lookup (table J z (rowsSpec J a)) j = assemble z a j := by
  simp only [lookup, table, rowsSpec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hj), Option.map_some, Option.getD_some]
  exact evalRow_eq _ _ _

def evalRows (D K : ℕ) (z : Digits d) (u v w : Rows) : Measured (ℤ × ℤ) :=
  let us := table (2*K) z u
  let vs := table K z v
  let ws := table K z w
  evalPair (d * D^2) K (lookup us) (lookup vs) (lookup ws)

theorem table_correct {r : Finset (α × β)} {x : α → Digits d} {y : β → Digits d}
    {z : Digits d} {f : α → ℤ} {g : β → ℤ} {a : Rows}
    (ha : a = rowsSpec J (expandedRead r x y f g)) (hj : j ≤ J) :
    lookup (table J z a) j = moment r (fun i => score (discrepancy x y z i)) (outer f g) j := by
  rw [ha, table_lookup hj]
  exact assemble_correct (fun _ => rfl)

theorem evalRows_value {p D K : ℕ} (hp : 2*D < p) {r : Finset (α × β)}
    {x : α → Digits d} {y : β → Digits d} {z : Digits d}
    (he : ∀ i ∈ r, ∀ l, (discrepancy x y z i l).natAbs ≤ D)
    (hk : (r.image fun i => residues p (discrepancy x y z i)).card ≤ K)
    {f a : α → ℤ} {g b : β → ℤ} {u v w : Rows}
    (hu : u = rowsSpec (2*K) (expandedRead r x y (fun _ => 1) (fun _ => 1)))
    (hv : v = rowsSpec K (expandedRead r x y f g))
    (hw : w = rowsSpec K (expandedRead r x y a b)) :
    (evalRows D K z u v w).value =
      (∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer f g i else 0,
       ∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer a b i else 0) := by
  simp only [evalRows, evalPair_value]
  apply recoverPair_digits hp he hk
  · intro j hj
    simpa [outer, moment] using table_correct (z := z) hu hj
  · exact fun _ hj => table_correct hv hj
  · exact fun _ hj => table_correct hw hj

end Word3.Zero
