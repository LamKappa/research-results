import RP.SF167.SparsePack
/-! Fully specified mathematical specialization. Only the original graph
and its input index types enter the top-level definitions. -/
namespace R67.Orders
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq D] [QCode V] [QCode E] [QCode D] [Fintype D] [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V] {g : Net V E D} {es : List E} {P F : Finset E}
    {f : Mask D → D} {h : History E}

def order (E : Type) [Fintype E] [QCode E] := (univ : Finset E).serial
theorem listed (E : Type) [Fintype E] [QCode E] (i : E) : i ∈ order E := by simp [order]

variable (g : Net V E D)
def output := (schedule g (order E)).solvesWith g (order E)
def lp := LP.costs (row g (order E)) g (order E)
def randomized := Front.randomized (row g (order E)) g (order E)
def random := if g.possible then (randomized g).totalRandom g (order E) else Lottery.leaf none

theorem deterministic : g.returned (output g) (33567/20000) := by
  rw [output,exact_schedule]
  exact Front.compressed _ _ _ (listed E) (fun hg => valid hg (listed E))

theorem same (hg : g.possible) :
    ∃ H, output g = some H ∧ g.serves H ∧ g.forest H ∧ g.opt ∅ ∈ lp g ∧
      g.opt ∅ ≤ g.bill H ∧ ∀ c ∈ lp g, g.bill H ≤ (33567/20000)*c := by
  rw [output,exact_schedule]
  exact LP.all_points hg (listed E) (valid hg (listed E))

theorem random_path (hg : g.possible) :
    (random g).always (fun y => ∃ H, y = some H ∧ g.serves H ∧ g.forest H) ∧
    (random g).mean (fun y => g.bill (y.getD ∅)) ≤ (33567/20000)*g.opt ∅ ∧
    (random g).consumes (Fintype.card E * need (Net.orderBound V E)) := by
  rw [random,ite_eq_left hg]
  obtain ⟨hout,hprice⟩ := Front.random_delivery _ _ _ hg (listed E) (valid hg (listed E))
  refine ⟨hout,hprice,?_⟩
  unfold Program.totalRandom
  rw [Lottery.budget_image]
  exact Program.bit_budget _ _ (size hg (listed E)) _ _

theorem reject (hg : ¬g.possible) :
    random g = Lottery.leaf none ∧ ¬∃ F, g.serves F :=
  ⟨ite_eq_right hg,mt g.possible_iff.mpr hg⟩
end
end R67.Orders
