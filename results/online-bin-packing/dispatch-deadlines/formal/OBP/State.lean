import OBP.Clock
import OBP.Params
import OBP.Stock

/-! Version 2 shares the inventory argument between the two lower bounds.
The cap is carried on every actual input prefix, including the early bins. -/
noncomputable section
namespace OBP

structure Plan where
  u : ℝ
  cap : ℝ
  medium : ℝ → Prop
  ρ : ℝ
  γ : ℝ
  fee : ℝ
  bonus : ℝ
  gain : ℝ

/-- Per-phase obligations. In particular the size cap holds on *both*
opening and reused items, irrespective of their dispatch times. -/
def Plan.Outcome (d : Plan) (e a b : Multiset ℝ) (k : ℕ) : Prop :=
  e.sum + (k : ℝ)*d.u = 1 ∧ (∀ x ∈ e, x ≤ d.cap) ∧
  (∀ x ∈ a, x = d.u) ∧ (∀ x ∈ b, d.medium x) ∧
  let f := a.sum - (k : ℝ)*d.u
  let j := f - (b.card : ℝ)*d.fee
  let p := (e.card : ℝ) - d.ρ - d.γ*(f + b.sum)
  (-1 : ℝ) ≤ j ∧ d.gain ≤ p ∧ 0 ≤ p + d.bonus*j

def Plan.Phases (d : Plan) : Prop :=
  ∀ S : List ℝ → Multiset ℝ → Multiset ℝ → Prop,
    S [] 0 0 → ExtendsPhase S →
      ∃ L e a b k, S L e (a + b) ∧ d.Outcome e a b k

structure Plan.Bounds (d : Plan) : Prop where
  pos : 0 < d.u
  small : d.u ≤ d.cap
  unit : d.cap ≤ 1
  med : ∀ x, d.medium x → x ≤ d.cap
  fee : 0 ≤ d.fee
  bonus : 0 ≤ d.bonus
  gain : 0 < d.gain
  rate : 0 < d.ρ
  late : d.ρ - 1 ≤ d.γ*(1-d.u)
  charge : 0 < d.γ
  rounding : d.γ*(1-d.u) ≤ 2

structure State (A : Online) (d : Plan) where
  xs : List Item
  l : ℝ
  u : ℝ
  g : Gap A xs l u
  bounded : ∀ x ∈ xs, x.s ≤ d.cap
  B : ℕ
  past : Bin
  s : Bin
  m : Bin
  partition : (xs : Bin) = past + (s+m)
  early : Pack B past
  tiny : ∀ x ∈ s, x.s = d.u
  medium : ∀ x ∈ m, d.medium x.s
  spans : ∀ x ∈ s+m, x.a ≤ l ∧ u ≤ x.d

namespace State
variable {A : Online} {d : Plan} (w : State A d)
def J := vol w.s - (w.m.card:ℝ)*d.fee
def P := (cost A w.xs:ℝ) - d.ρ * w.B - d.γ * vol (w.s+w.m)
def Q := w.P + d.bonus*w.J
end State

def Plan.PackStock (d : Plan) : Prop :=
  ∀ s m : Bin, (∀ x ∈ s, x.s = d.u) → (∀ x ∈ m, d.medium x.s) →
    (m.card:ℝ)*d.fee + 1 ≤ vol s → Efficient (1-d.u) (s+m)

def WinAt (A : Online) (η r C : ℝ) (m : ℕ) : Prop :=
  ∃ xs : List Item, Valid xs ∧ (∀ x ∈ xs, x.s ≤ η) ∧
    m ≤ opt xs ∧ r * opt xs + C < cost A xs

end OBP
