import Word3.ColumnOrder

/-!
Random access to the exact ordered monomials consumed by the terminal.
Each recursive digit is a pair (source digit index, one of six tags).
The next term index is the remainder, which avoids list traversal.
-/
namespace Word3.Columns
open Word3.Zero

variable {α β : Type} {D j i k l z r : ℕ}

private theorem flat_size (xs : List α) (f : α → List β) (r : ℕ)
    (h : ∀ x, (f x).length = r) : (xs.flatMap f).length = xs.length * r := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,h,ih,Nat.add_comm]

private theorem flat_at (xs : List α) (f : α → List β) (r : ℕ)
    (h : ∀ x, (f x).length = r) (hi : i < xs.length) (hk : k < r) :
    (xs.flatMap f)[i*r+k]'(by rw [flat_size _ _ r h]; exact Kron.block_lt hi hk)
      = (f xs[i])[k]'(by rw [h];exact hk) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    cases i with
    | zero =>
      rw [List.getElem_append_left (by simp [h,hk])]
      simp
    | succ i =>
      have hlo : (f x).length ≤ (i+1)*r+k := by rw [h,Nat.succ_mul];omega
      rw [List.getElem_append_right hlo,List.getElem_cons_succ]
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have he : (i+1)*r+k-(f x).length = i*r+k := by rw [h,Nat.succ_mul];omega
      simpa only [he] using ih hi'

private theorem flat_index (xs : List α) (f : α → List β) (r : ℕ)
    (h : ∀ x, (f x).length = r) (hr : 0 < r) (hz : z < (xs.flatMap f).length) :
    (xs.flatMap f)[z] =
      (f (xs[z/r]'(by apply (Nat.div_lt_iff_lt_mul hr).mpr; rwa [flat_size _ _ r h] at hz)))[z%r]'(by rw [h]; exact Nat.mod_lt _ hr) := by
  have hi := (Nat.div_lt_iff_lt_mul hr).mpr
    (show z < xs.length*r by rwa [flat_size _ _ r h] at hz)
  have he : z/r*r+z%r = z := by rw [Nat.mul_comm,Nat.div_add_mod]
  simpa only [he] using flat_at xs f r h hi (Nat.mod_lt z hr)

theorem atom_index (hz : z < (atoms D).length) :
    (atoms D)[z] =
      (⟨z / 6,by rw [atoms_length] at hz; omega⟩,⟨z%6, Nat.mod_lt _ (by decide)⟩) := by
  unfold atoms at hz ⊢
  rw [flat_index _ _ 6 (fun _ => by simp) (by decide) hz]
  simp

theorem term_index (hD : 0 < D) (hz : z < (terms D (j+1)).length) :
    (terms D (j+1))[z] =
      Fin.cons ((atoms D)[z / (6*D)^j]'(by
          rw [terms_length,Nat.pow_succ'] at hz
          rw [atoms_length]
          exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr hz))
        ((terms D j)[z % (6*D)^j]'(by rw [terms_length];exact Nat.mod_lt _ (Nat.pow_pos (by omega)))) := by
  simp only [terms] at hz ⊢
  rw [flat_index _ _ ((6*D)^j) (fun _ => by rw [List.length_map,terms_length])
    (Nat.pow_pos (by omega)) hz,List.getElem_map]

def atomValue (f : ℤ → Fin 6 → ℤ) (b val D q : ℕ) :=
  f (↑(Carry.digit b val (q/6%D))) ⟨q%6, Nat.mod_lt _ (by decide)⟩

def coeff (f : ℤ → Fin 6 → ℤ) (b val D : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | j+1, z =>
    atomValue f b val D (z / (6*D)^j) * coeff f b val D j (z % (6*D)^j)

theorem coeff_eq (f : ℤ → Fin 6 → ℤ) (b off d : ℕ) (a : ℤ)
    (hz : z < (terms (d+1) j).length) :
    coeff f b (Carry.shifted off a) (d+1) j z =
    factor f (Cell.src d b off a) (terms (d+1) j)[z] := by
  induction j generalizing z with
  | zero => simp [coeff,factor]
  | succ j ih =>
    rw [coeff,term_index (by omega),atom_index,ih (by rw [terms_length]; exact Nat.mod_lt _ (Nat.pow_pos (by omega)))]
    have hlt : z / (6*(d+1))^j / 6 < d+1 := by
      rw [terms_length,Nat.pow_succ'] at hz
      have h := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < 6*(d+1)))).mpr hz
      omega
    rw [atomValue,Nat.mod_eq_of_lt hlt,factor,factor,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Cell.src]

end Word3.Columns
