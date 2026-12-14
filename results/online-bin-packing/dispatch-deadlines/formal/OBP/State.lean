import OBP.Clock
import OBP.Params
import OBP.Stock

namespace OBP

/-- A feasible prefix together with its offline partition. The uncommitted
items in s,m all span the next gap. No online decisions are held over. -/
structure State (A : Online) (q : ℝ) where
  xs : List Item
  l : ℝ
  u : ℝ
  g : Gap A xs l u
  B : ℕ
  past : Bin
  s : Bin
  m : Bin
  partition : (xs : Bin) = past + (s+m)
  early : Pack B past
  tiny : ∀ x ∈ s, x.s = q
  medium : ∀ x ∈ m, x.s = 1/3 ∨ x.s = 1/3+6*q
  spans : ∀ x ∈ s+m, x.a ≤ l ∧ u ≤ x.d

namespace State
variable {A : Online} {q : ℝ} (w : State A q)
noncomputable def J := vol w.s - (w.m.card:ℝ)/6
noncomputable def P := (cost A w.xs:ℝ) - rate q * w.B - 9/7 * vol (w.s+w.m)
noncomputable def Q := w.P + 3/7*w.J
end State

def Win (A : Online) (r C : ℝ) (m : ℕ) : Prop :=
  ∃ xs : List Item, Valid xs ∧ m ≤ opt xs ∧ r * opt xs + C < cost A xs
end OBP
