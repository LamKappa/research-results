import Word3.ZeroWidth

/-!
Local operation budget for forming and consuming finite rows. The upstream routine
must provide exactly the requested bilinear sums. Its running time, its transient
integers, and the uniform short-word simulation are separate obligations.
-/

namespace Word3.Zero

variable {d j J K c D L : ℕ}

/-- Pessimistic traversal budget for an atom list, counting range generation,
    mapping, flatMap and append as in the scalar tuple enumeration. -/
def atomsWork (d : ℕ) := (3*d+1) + d*(1+(3*6+1)+(3*6+1)+(2*6+1)) + 1

/-- Generate the ordered terms once per row. A Fin.cons stores a head and a tail.
    Access to position i visits at most i+1 links and is charged separately. -/
def termsWork (d : ℕ) : ℕ → ℕ
  | 0 => 2
  | j+1 =>
    let t := (terms d j).length
    termsWork d j + atomsWork d + 1 + (atoms d).length * (1+(3*t+1)+(2*t+1))

theorem termsWork_bound (d j : ℕ) : termsWork d j ≤ (2+18*j)*(6*d+1)^j := by
  induction j with
  | zero => simp [termsWork]
  | succ j ih =>
    have hm : (6*d+1)^j ≤ (6*d+1)^(j+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁ := ih.trans (Nat.mul_le_mul_left _ hm)
    have h₂ : 6*d+1 ≤ (6*d+1)^(j+1) := by
      simpa using Nat.pow_le_pow_right (n := 6*d+1) (by omega) (show 1 ≤ j+1 by omega)
    have h₃ : (6*d)^(j+1) ≤ (6*d+1)^(j+1) := Nat.pow_le_pow_left (Nat.le_succ (6*d)) (j+1)
    have he : termsWork d (j+1) = termsWork d j + 73*d + 3 + 5*(6*d)^(j+1) := by
      simp only [termsWork, atoms_length, atomsWork, terms_length, pow_succ]
      ring
    rw [he, show 2+18*(j+1) = (2+18*j)+18 by omega, Nat.add_mul]
    omega

/-- Per coordinate, reserve two traversals of the tuple, a digit access, up to
    six tag checks, at most one scalar operation, a product update, and three
    operations for producing and consuming the coefficient list. -/
def factorWork (j : ℕ) := 2 + j*(2*(j+1)+12)

theorem factorWork_mono (h : j ≤ J) : factorWork j ≤ factorWork J :=
  Nat.add_le_add_left (Nat.mul_le_mul h (by omega)) _

/-- Zip the row with the terms, multiply and add. Two list cases, one output cons,
    a case in the sum traversal, and one product and one addition per pair. -/
def rowWork (d j : ℕ) := termsWork d j + 3 + (terms d j).length * (factorWork j + 6)

def rowCoeff (J : ℕ) := (2+18*J) + 3 + (factorWork J + 6)

theorem rowWork_bound (d : ℕ) (h : j ≤ J) :
    rowWork d j ≤ rowCoeff J * (6*d+1)^J := by
  have h₁ := (termsWork_bound d j).trans (Nat.mul_le_mul (show 2+18*j ≤ 2+18*J by omega)
    (Nat.pow_le_pow_right (by omega) h))
  have h₂ : 3 ≤ 3*(6*d+1)^J := by
    simpa using Nat.mul_le_mul_left 3 (Nat.one_le_pow J (6*d+1) (by omega))
  have h₃ : (6*d)^j ≤ (6*d+1)^J :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) h)
  rw [rowWork, terms_length, Nat.mul_comm _ (factorWork j + 6), rowCoeff, Nat.add_mul (2+18*J+3), Nat.add_mul (2+18*J) 3]
  exact Nat.add_le_add (Nat.add_le_add h₁ h₂)
    (Nat.mul_le_mul (Nat.add_le_add_right (factorWork_mono h) _) h₃)

/-- Account for constructing the range and table. Row lookup j traverses at most
    j+1 nodes, allowing a case and an index decrement per node. -/
def tableWork (d J : ℕ) := (3*(J+1)+2) +
  ((List.range (J+1)).map (fun j => 2 + 2*(j+1) + rowWork d j)).sum

def tableCoeff (J : ℕ) := (3*(J+1)+2) + (J+1) * (2 + 2*(J+1) + rowCoeff J)

theorem tableWork_bound (d J : ℕ) : tableWork d J ≤ tableCoeff J * (6*d+1)^J := by
  have hpos := Nat.one_le_pow J (6*d+1) (by omega)
  have h₁ : 3*(J+1)+2 ≤ (3*(J+1)+2)*(6*d+1)^J := by
    simpa using Nat.mul_le_mul_left (3*(J+1)+2) hpos
  have h₂ : 2 + 2*(J+1) ≤ (2 + 2*(J+1))*(6*d+1)^J := by
    simpa using Nat.mul_le_mul_left (2 + 2*(J+1)) hpos
  rw [tableWork, tableCoeff, Nat.add_mul, Nat.mul_assoc (J+1)]
  apply Nat.add_le_add h₁
  have hsum := List.sum_le_length_nsmul
    ((List.range (J+1)).map (fun j => 2 + 2*(j+1) + rowWork d j))
    ((2 + 2*(J+1) + rowCoeff J) * (6*d+1)^J) (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hj' := Nat.le_of_lt_succ (List.mem_range.mp hj)
      rw [Nat.add_mul]
      exact Nat.add_le_add (by omega) (rowWork_bound _ hj'))
  simpa using hsum

/-- The local budget includes the three table builds and even a linear scan
    of each moment list on every scalar access. It excludes making the readouts. -/
def localWork (d K : ℕ) (q : Measured (ℤ × ℤ)) :=
  tableWork d (2*K) + 2*tableWork d K + (2*(2*K+1)) * q.work

def tablesCoeff (K : ℕ) := tableCoeff (2*K) + 2 * tableCoeff K

def scalarCoeff (K : ℕ) := (2*(2*K+1)) * scalarFactor K

theorem localWork_bound {q : Measured (ℤ × ℤ)}
    (hw : q.work ≤ scalarFactor K * (d*D^2+1)^K) :
    localWork d K q ≤ tablesCoeff K * (6*d+1)^(2*K) + scalarCoeff K * (d*D^2+1)^K := by
  have ht := (tableWork_bound d K).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (show K ≤ 2*K by omega)))
  rw [localWork, tablesCoeff, Nat.add_mul, Nat.mul_assoc 2 (tableCoeff K), scalarCoeff, Nat.mul_assoc (2*(2*K+1)) (scalarFactor K)]
  exact Nat.add_le_add (Nat.add_le_add (tableWork_bound _ _) (Nat.mul_le_mul_left 2 ht))
    (Nat.mul_le_mul_left _ hw)

theorem growth_bound (a b : ℕ) (hL : 1 ≤ L) (hd : d ≤ c*L) :
    (a*d+1)^b ≤ (a*c+1)^b * L^b := by
  rw [← Nat.mul_pow]
  have hmul := Nat.mul_le_mul_left a hd
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  exact Nat.pow_le_pow_left (by omega) _

def localCoeff (c D K : ℕ) :=
  tablesCoeff K * (6*c+1)^(2*K) + scalarCoeff K * (D^2*c+1)^K

theorem localWork_poly {q : Measured (ℤ × ℤ)} (hL : 1 ≤ L) (hd : d ≤ c*L)
    (hw : q.work ≤ scalarFactor K * (d*D^2+1)^K) :
    localWork d K q ≤ localCoeff c D K * L^(2*K) := by
  have hs := growth_bound (D^2) K hL hd
  rw [Nat.mul_comm (D^2) d] at hs
  have hs' := hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL
    (show K ≤ 2*K by omega)))
  apply (localWork_bound hw).trans
  rw [localCoeff, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc (scalarCoeff K)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (growth_bound 6 _ hL hd))
    (Nat.mul_le_mul_left _ hs')

def queryCoeff (c K : ℕ) := (4*K+3)*(6*c+1)^(2*K)

theorem queries_poly (hL : 1 ≤ L) (hd : d ≤ c*L) (K : ℕ) :
    queries d (2*K) + queries d K + queries d K ≤ queryCoeff c K * L^(2*K) := by
  rw [queryCoeff, Nat.mul_assoc]
  exact (triple_queries_bound d K).trans (Nat.mul_le_mul_left _ (growth_bound 6 _ hL hd))

/-- Per original source record. For each readout, one factor and one final
    multiplication suffice, with no input-dependent choice of terms. -/
def sourceWork (d K : ℕ) :=
  (factorWork (2*K) + 1) * (queries d (2*K) + queries d K + queries d K)

theorem sourceWork_poly (hL : 1 ≤ L) (hd : d ≤ c*L) (K : ℕ) :
    sourceWork d K ≤ ((factorWork (2*K) + 1) * queryCoeff c K) * L^(2*K) := by
  rw [sourceWork, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (queries_poly hL hd K)

end Word3.Zero
