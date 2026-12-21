import Word3.ZeroDigits
import Mathlib.Algebra.BigOperators.Fin

/-!
The j-th moment is a sum over ordered j-tuples of six coordinate terms.
Each term requires a single weighted bilinear read. The same record set
is used throughout. Integer signs and constants sit on the target side.
-/

namespace Word3.Zero

variable {d j : ℕ} {α β : Type*}

abbrev Atom (d : ℕ) := Fin d × Fin 6
abbrev Term (d j : ℕ) := Fin j → Atom d

theorem card_terms (d j : ℕ) : Fintype.card (Term d j) = (6*d)^j := by
  simp [Term, Atom, Nat.mul_comm]

def xTerm (x : ℤ) : Fin 6 → ℤ
  | 0 => x*x
  | 1 => 1
  | 2 => 1
  | 3 => x
  | 4 => x
  | 5 => 1

def yTerm (y : ℤ) : Fin 6 → ℤ
  | 0 => 1
  | 1 => y*y
  | 2 => 1
  | 3 => y
  | 4 => 1
  | 5 => y

def zTerm (z : ℤ) : Fin 6 → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => z*z
  | 3 => 2
  | 4 => -2*z
  | 5 => -2*z

theorem six_terms (x y z : ℤ) :
    (x + y - z)^2 = ∑ t : Fin 6, xTerm x t * yTerm y t * zTerm z t := by
  simp [Fin.sum_univ_succ, xTerm, yTerm, zTerm]
  ring

def factor (f : ℤ → Fin 6 → ℤ) (a : Digits d) (t : Term d j) : ℤ :=
  ∏ k, f (a (t k).1) (t k).2

theorem score_expansion (x y z : Digits d) :
    (score (errors x y z) : ℤ) =
      ∑ a : Atom d, xTerm (x a.1) a.2 * yTerm (y a.1) a.2 * zTerm (z a.1) a.2 := by
  rw [score_cast, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => six_terms (x i) (y i) (z i)

theorem score_power (x y z : Digits d) (j : ℕ) :
    (score (errors x y z) : ℤ)^j =
      ∑ t : Term d j, factor xTerm x t * factor yTerm y t * factor zTerm z t := by
  rw [score_expansion, Fintype.sum_pow]
  simp only [factor, Finset.prod_mul_distrib]

/-- Specification of a weighted read. Does not prescribe enumerating the cell. -/
def bilinear (r : Finset (α × β)) (f : α → ℤ) (g : β → ℤ) : ℤ :=
  ∑ i ∈ r, f i.1 * g i.2

def expandedRead (r : Finset (α × β)) (x : α → Digits d) (y : β → Digits d)
    (f : α → ℤ) (g : β → ℤ) (j : ℕ) (t : Term d j) : ℤ :=
  bilinear r (fun i => f i * factor xTerm (x i) t) (fun i => g i * factor yTerm (y i) t)

/-- A moment is assembled from the target digits and the signed readouts alone. -/
def assemble (z : Digits d) (a : (j : ℕ) → Term d j → ℤ) (j : ℕ) : ℤ :=
  ∑ t : Term d j, a j t * factor zTerm z t

def discrepancy (x : α → Digits d) (y : β → Digits d) (z : Digits d)
    (i : α × β) : Digits d := errors (x i.1) (y i.2) z

def outer (f : α → ℤ) (g : β → ℤ) (i : α × β) : ℤ := f i.1 * g i.2

theorem assemble_correct {r : Finset (α × β)} {x : α → Digits d} {y : β → Digits d}
    {z : Digits d} {f : α → ℤ} {g : β → ℤ} {a : (j : ℕ) → Term d j → ℤ}
    (h : ∀ t, a j t = expandedRead r x y f g j t) :
    assemble z a j = moment r (fun i => score (discrepancy x y z i)) (outer f g) j := by
  simp only [assemble, h, expandedRead, bilinear, Finset.sum_mul]
  rw [Finset.sum_comm, moment]
  apply Finset.sum_congr rfl
  intro i _
  rw [discrepancy, score_power, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold outer
  ring

/-- Terminal computation from the three families of signed readouts. -/
def fromReads (D K : ℕ) (z : Digits d) (u v w : (j : ℕ) → Term d j → ℤ) : ℤ × ℤ :=
  recoverPair (d * D^2) K (assemble z u) (assemble z v) (assemble z w)

theorem fromReads_correct {p D K : ℕ} (hp : 2*D < p) {r : Finset (α × β)}
    {x : α → Digits d} {y : β → Digits d} {z : Digits d}
    (he : ∀ i ∈ r, ∀ l, (discrepancy x y z i l).natAbs ≤ D)
    (hk : (r.image fun i => residues p (discrepancy x y z i)).card ≤ K)
    {f a : α → ℤ} {g b : β → ℤ} {u v w : (j : ℕ) → Term d j → ℤ}
    (hu : ∀ j ≤ 2*K, ∀ t, u j t = expandedRead r x y (fun _ => 1) (fun _ => 1) j t)
    (hv : ∀ j ≤ K, ∀ t, v j t = expandedRead r x y f g j t)
    (hw : ∀ j ≤ K, ∀ t, w j t = expandedRead r x y a b j t) :
    fromReads D K z u v w =
      (∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer f g i else 0,
       ∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer a b i else 0) := by
  apply recoverPair_digits hp he hk
  · intro j hj
    simpa [outer, moment] using assemble_correct (z := z) (hu j hj)
  · exact fun j hj => assemble_correct (hv j hj)
  · exact fun j hj => assemble_correct (hw j hj)

end Word3.Zero
