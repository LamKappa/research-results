import DD.Block.Fee
import DD.Block.Repair
namespace DD.Block
open KSum Finset Clock Budget Twig
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
    {X Y : Branch V} {R c u : ℝ} {k : ℕ} {f : Finset V → ℝ}

/-- Unspent contact intervals form a prefix of one chain. At its end
the prescribed f already works under every realization. -/
inductive Chain (A : World V ι) (R : ℝ) (f : Finset V → ℝ) :
    ℕ → Branch V → ℝ → Prop where
  | done {X : Branch V} : Branch.Gain X R f → Chain A R f 0 X 0
  | more {X Y : Branch V} {c : ℝ} {k : ℕ} : Rung A X Y → Chain A R f k Y c →
      Chain A R f (k+1) X (reward A X Y + c)

namespace Chain
theorem pop (h : Chain A R f (k+1) X c) :
    ∃ Y d, Rung A X Y ∧ Chain A R f k Y d ∧ c = reward A X Y + d := by
  cases h with | more a b => exact ⟨_,_,a,b,rfl⟩
theorem tail (h : Chain A R f 0 X c) : X.Gain R f ∧ c = 0 := by
  cases h with | done a => exact ⟨a,rfl⟩
theorem output (h : Chain A R f k X c) : X.Gain R f ∧ 0 ≤ c := by
  induction h with
  | done a => exact ⟨a,le_rfl⟩
  | more a _ ih => exact ⟨a.next_gain ih.1,add_nonneg a.reward_nonneg ih.2⟩
end Chain

def Success (A : World V ι) (R : ℝ) (f : Finset V → ℝ) (X : Branch V) (c u : ℝ) :=
  ∃ d, X.Gain R d ∧ u/1000000 + A.first f ≤ A.first d+c

theorem count {B : Finset V} {a b k : V} (g : X.Gain R f) (c0 : 0 ≤ c) (u0 : 0 ≤ u)
    (q : Room A B a b k)
    (spend : ∀ S, B ⊆ S → a ∉ S → b ∉ S → k ∉ S → X.Solid R S (f S + u/100)) :
    Success A R f X c u := by
  refine ⟨fun S => f S + u/100 * event B a b k S,?_,?_⟩
  · intro S
    change X.Solid R S (f S + u/100 * event B a b k S)
    rw [event_hit];split
    · rename_i y
      rw [mul_one];exact spend S y.1 y.2.1 y.2.2.1 y.2.2.2
    · rw [mul_zero,add_zero];exact g S
  rw [Lin.add,Lin.mul]
  linarith only [c0,mul_le_mul_of_nonneg_left (income q) u0]

theorem clear_step {Z : Branch V} (i : Rung A X Y) (j : Rung A Y Z)
    (x : Band u X) (y : Band u Y) (p : reward A X Y + c < u/1000000) (d : 0 ≤ c) :
    Clear A X.v Y.v Z.v ∧ c < u/1000000 :=
  ⟨i.quiet j x y (by linarith only [p,d]),by linarith only [p,i.reward_nonneg]⟩
end
end DD.Block
