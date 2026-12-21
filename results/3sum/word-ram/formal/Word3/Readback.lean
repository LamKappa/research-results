import Word3.Witness
import Mathlib.Algebra.BigOperators.Pi

/-! Mathematical correctness of assembling the collision totals and
the finite moment tables. The three requirements on table generation,
the cell support and projection fidelity are explicit. -/
namespace Word3.Readback
open Carry Accounting Labels Witness Cell

variable {H L : Type} [DecidableEq H] [DecidableEq L] [AddCommGroup H] [AddCommGroup L]
variable {x : Instance} {d b m p n K κ h : ℕ} {c : ℤ} {q : Pattern d}
variable {t : Tags H L} {e : H}

def tally (x : Instance) (b m : ℕ) (c : ℤ) (q : Pattern d) (s : Finset Pair) : ℤ × ℤ :=
  (accepted b m c q s (countWeight x), accepted b m c q s (valueWeight x))

def pieces (x : Instance) (t : Tags H L) (c : ℤ) : Option (Option H) → Finset Pair
  | none => bucket (layout x t) (pairsAll x) none
  | some none => bucket (layout x t) (pairsAll x) (some none)
  | some (some i) => live x t c i

theorem sub (x : Instance) (t : Tags H L) (c : ℤ) (i : Option (Option H)) :
    pieces x t c i ⊆ pairsAll x := by
  rcases i with _|(_|i)
  · exact Finset.filter_subset _ _
  · exact Finset.filter_subset _ _
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

def answer (b m K : ℕ) (c : ℤ) (q : Pattern d)
    (da db : ℤ × ℤ) (tables : H → Tables) : Option (Option H) → ℤ × ℤ
  | none => da
  | some none => db
  | some (some i) => extract b m K c q (tables i)

structure Sheet (H : Type) where
  first : ℤ × ℤ
  second : ℤ × ℤ
  data : H → Tables

def eval (b m K : ℕ) (c : ℤ) (sheet : Pattern d → Sheet H)
    (a : Pattern d × Option (Option H)) :=
  answer b m K c a.1 (sheet a.1).first (sheet a.1).second (sheet a.1).data a.2

structure Consistent (x : Instance) (b m p K : ℕ) (c : ℤ)
    (tags : Pattern d → Tags H L) (sheet : Pattern d → Sheet H) : Prop where
  first : ∀ q, (sheet q).first = tally x b m c q (pieces x (tags q) c none)
  second : ∀ q, (sheet q).second = tally x b m c q (pieces x (tags q) c (some none))
  entries : ∀ q i, (sheet q).data i = required x d b m K (live x (tags q) c i)
  bound : ∀ q i, ((live x (tags q) c i).image fun r =>
       Word3.Zero.residues p (err b m c q r)).card ≤ K
  projection : ∀ q, ∀ r ∈ pairsAll x, good b m c q r → pass (tags q) c r = true

variable {tags : Pattern d → Tags H L} {sheet : Pattern d → Sheet H}

theorem eval_eq (hb : 0 < b) (hp : 4*b < p)
    (hs : Consistent x b m p K c tags sheet) (a : Pattern d × Option (Option H)) :
    eval b m K c sheet a = tally x b m c a.1 (pieces x (tags a.1) c a.2) := by
  rcases a with ⟨q, _|(_|i)⟩
  · exact hs.first q
  · exact hs.second q
  · exact extract_eq x hb hp c q _ _ (hs.bound q i) (hs.entries q i)

theorem positive (hb : 0 < b) (hp : 4*b < p)
    (hs : Consistent x b m p K c tags sheet) (a : Pattern d × Option (Option H)) :
    0 < (eval b m K c sheet a).1 ↔
      ∃ r ∈ pieces x (tags a.1) c a.2, good b m c a.1 r := by
  rw [eval_eq hb hp hs a]
  exact accepted_pos (sub x _ c _)

theorem nonnegative (hb : 0 < b) (hp : 4*b < p)
    (hs : Consistent x b m p K c tags sheet) (a : Pattern d × Option (Option H)) :
    0 ≤ (eval b m K c sheet a).1 := by
  rw [eval_eq hb hp hs a]
  apply Finset.sum_nonneg
  intro r hr
  split
  · exact (count_pos (sub x _ c _ hr)).le
  · exact le_rfl

variable [Fintype H]

theorem totals (hx : Admissible x n κ h) (hb : 0 < b) (hp : 4*b < p)
    (hd : 4*n^κ < b^(d+1)) (k : Fin x.c)
    (hs : Consistent x b (n^κ) p K (x.C k) tags sheet) :
    ∑ a, eval b (n^κ) K (x.C k) sheet a =
      (((x.pairs k).length : ℤ), x.weighted k) := by
  simp_rw [eval_eq hb hp hs]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option, pieces]
  have hres := counts_weights hx hb hd k (fun q => layout x (tags q))
    (fun q => pass (tags q) (x.C k)) hs.projection
  apply Prod.ext
  · simp only [Prod.fst_sum, Prod.fst_add, tally]
    exact hres.1
  · simp only [Prod.snd_sum, Prod.snd_add, tally]
    exact hres.2

end Word3.Readback
