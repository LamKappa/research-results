import EF.Scale
import EF.Reserve

/-!
A time-independent rule can be specified by a comparison between two feasible
bins. The second argument is the newer one. Consistency is only needed on
states actually reached. The existence of a matching online algorithm is
retained as a premise of the characterization.
-/

namespace OBP.EF.Batch
abbrev Bag := Multiset ℝ
abbrev Pref := ℝ → Bag → Bag → Prop
noncomputable def bag (b : Bin) : Bag := b.map Item.s

def select (P : Pref) : Choice := fun x p b q =>
  (∀ c ∈ p, Can c x → ¬P x.s (bag c) (bag b)) ∧
  (∀ c ∈ q, Can c x → P x.s (bag b) (bag c))

/-- Reachable states in ordinary bin packing, newest bin first.
The two alternatives are forced opening and a preferred feasible placement. -/
inductive Plain (P : Pref) : List Bag → Prop
  | nil : Plain P []
  | fresh {l} {s : ℝ} : Plain P l → 0 < s → s ≤ 1 →
      (∀ c ∈ l, 1 < c.sum+s) → Plain P ({s} :: l)
  | reuse {p q : List Bag} {b : Bag} {s : ℝ} : Plain P (p ++ b::q) → 0 < s → s ≤ 1 →
      b.sum+s ≤ 1 → (∀ c ∈ p, c.sum+s ≤ 1 → ¬P s c b) →
      (∀ c ∈ q, c.sum+s ≤ 1 → P s b c) →
      Plain P (p ++ (s ::ₘ b)::q)

/-- One distinguished occurrence per bin. The cheapest total distinguished
size is precisely the sum of the bin minima. -/
inductive Label : List Bag → Bag → Bag → Prop
  | nil : Label [] 0 0
  | cons {l E W} {s : ℝ} {b : Bag} :
    Label l E W → Label ((s ::ₘ b)::l) (s ::ₘ E) (b+W)

def Test (P : Pref) : Prop :=
  ∀ l E W, Plain P l → Label l E W → E.sum ≤ 1 →
    7 * (l.length:ℝ) ≤ 7 + 9 * (E.sum+W.sum)

def Criterion : Prop := ∀ (P : Pref) (A : Online), Obeys A (select P) →
  (Test P ↔ ∃ C : ℝ, ∀ xs, Valid xs → (cost A xs : ℝ) ≤ 16/7 * opt xs + C)

end OBP.EF.Batch
