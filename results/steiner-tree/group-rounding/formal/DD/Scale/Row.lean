import DD.Scale.Box
import DD.Scale.Total
import DD.Scale.Offsets
namespace DD.Scale
open KSum Physical Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def cell (ts : List V) (g : V → V) (p : V) := ts.filter fun i => decide (g i = p)

def chunk (buy : Engine V (Edge V E)) (G : Network V E) (w : E → ℚ) (vs : List V)
    (es : List E) (ts : List V) (f g : V → V) (b : ℚ) (y : V) :=
  box buy G w vs es f (f y) (cell ts g y) b

def row (buy : Engine V (Edge V E)) (G : Network V E) (w : E → ℚ) (vs : List V)
    (es : List E) (ts : List V) (f g : V → V) (b : ℚ) :=
  (ts.toFinset.image g).biUnion (chunk buy G w vs es ts f g b)


variable {buy : Engine V (Edge V E)} {G : Network V E} {w : E → ℚ}
    {vs ts : List V} {es : List E} {F P : Finset E}
    {f g j : V → V} {y : V} {ρ : ℕ} {a d : ℝ} {b : ℚ}

omit [DecidableEq E] in
theorem cell_eq (ts : List V) (g : V → V) (y : V) :
    (cell ts g y).toFinset = bucket ts.toFinset g y := by
  ext;simp [cell,bucket]

theorem row_step (p : Good buy ρ d) (pos : 0 ≤ d)
    (s : Band G (fee w) es.toFinset ts.toFinset f g a b)
    (sa : 0 < a) (ratio : (b:ℝ) ≤ ρ * a) (q : Level G (fee w) ts.toFinset F b j)
    (av : ∀ i, i ∈ vs) (ea : ∀ i, i ∈ es) (ne : ts.toFinset.Nonempty) (closed : Closed G f P) :
    let R := row buy G w vs es ts f g b
    Closed G g (P ∪ R) ∧ bill (fee w) (P ∪ R) ≤ bill (fee w) P +
      d*(capital G (fee w) ts.toFinset F b g - capital G (fee w) ts.toFinset F a f +
        b * count ts.toFinset j) := by
  intro R
  let pay := chunk buy G w vs es ts f g b
  have sub : F ⊆ es.toFinset := fun i _ => List.mem_toFinset.mpr (ea i)
  have correct (z) (m : z ∈ ts.toFinset.image g) :=
    box_correct p pos s sa ratio m sub q av ea (cell_eq ts g z)
  constructor
  · intro x
    by_cases e : x ∈ ts.toFinset
    · have h := mem_image_of_mem g e
      have u : x ∈ (cell ts g (g x)).toFinset := by rw [cell_eq];exact inside.mpr ⟨e,rfl⟩
      have v : g x ∈ (cell ts g (g x)).toFinset := by rw [cell_eq];exact s.big.point h
      have path : Reach G (P ∪ pay (g x)) x (g x) :=
        restored closed ea ((correct _ h).1 _ u _ v)
      have k : pay (g x) ⊆ R := fun i l => mem_biUnion.mpr ⟨_,h,l⟩
      exact reach_mono G (union_subset_union (Subset.refl _) k) path
    · rw [s.big.outside e]
  · refine (bill_union_le _ _ _ s.nn).trans (add_le_add le_rfl ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_left (total s sub q ne) pos)
    rw [mul_sum]
    exact (bill_paths_le (ts.toFinset.image g) pay (fee w) s.nn).trans
      (sum_le_sum (fun z h => (correct z h).2))
end
end DD.Scale
