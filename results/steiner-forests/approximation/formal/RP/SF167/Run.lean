import RP.SF167.QuickRows

/-! Mathematical entry points over nonnegative rationals. Infeasibility and
the ordinary certificate are tested before the expensive finite schemes. -/
namespace R67.Solver
open Finset
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E]
    [DecidableEq D] [QCode V] [QCode E] [QCode D] (g : Net V E D)
    {P F : Finset E} {es : List E} {x : E → ℚ}
open R67.Matrix

def accepts := passes g (Orders.order E)
def direct := pre g (Orders.order E)

noncomputable def solve : Option (Finset E) :=
  if g.possible then
    if accepts g then some (direct g) else Orders.output g
  else none

noncomputable def lottery : Lottery (Option (Finset E)) :=
  if g.possible then
    if accepts g then Lottery.leaf (some (direct g)) else Orders.random g
  else Lottery.leaf none

noncomputable def program : Matrix.Problem E D :=
  if g.possible then
    if accepts g then initialRows g else Matrix.system g
  else initialRows g

theorem reject (hg : ¬g.possible) :
    solve g=none ∧ lottery g=Lottery.leaf none ∧ ¬∃ F, g.serves F :=
  ⟨ite_eq_right hg,ite_eq_right hg,mt g.possible_iff.mpr hg⟩

theorem includes_all (hh : g.serves F) :
    ∃ z, original z=Net.paidBits F ∧ holds (program g).rows z := by
  rw [program,ite_eq_left (g.possible_iff.mpr ⟨F,hh⟩)]
  split
  · exact initial_all g hh
  exact Matrix.lifts_all _ hh

theorem feasible_opt (hg : g.possible) : g.opt ∅ ∈ ValuesOf (program g) := by
  obtain ⟨F,hf,he⟩ := g.optimal_minimal hg ∅
  have hs : g.serves F := by simpa [Net.completes] using hf.serves
  obtain ⟨z,hz,hr⟩ := includes_all g hs
  refine ⟨z,hr,?_⟩
  have hw : (program g).minimize=total g Matrix.Id.original := by
    rw [program,ite_eq_left hg];split <;> rfl
  rw [hw,total_eq]
  change g.value (original z) = _
  rw [hz,g.value_true,he]

theorem guarantee (hg : g.possible) :
    ∃ H, solve g=some H ∧ g.serves H ∧ g.forest H ∧
      g.opt ∅ ≤ g.bill H ∧
      ∀ c ∈ ValuesOf (program g), g.bill H ≤ (33567/20000)*c := by
  rw [solve,program,ite_eq_left hg,ite_eq_left hg]
  split
  next ht =>
    obtain ⟨hs,hf⟩ := pre_ok g hg (Orders.listed E)
    exact ⟨direct g,rfl,hs,hf,g.opt_le (by simpa [Net.completes,direct] using hs),
      fun _ h => initial_price g hg (Orders.listed E) ht h⟩
  obtain ⟨H,h1,h2,h3,_,h4,h5⟩ := Matrix.delivered g hg
  exact ⟨H,h1,h2,h3,h4,h5⟩

theorem deterministic : g.returned (solve g) (33567/20000) := by
  by_cases hg : g.possible
  · obtain ⟨H,he,hs,hf,_,hp⟩ := guarantee g hg
    have h0 := hp _ (feasible_opt g hg)
    rw [he]
    refine ⟨hs,hf,h0,?_⟩
    intro hz
    rw [hz,mul_zero] at h0
    exact le_antisymm h0 (g.bill_nn _)
  rw [(reject g hg).1]
  exact (reject g hg).2.2

theorem random_path (hg : g.possible) :
    (lottery g).always (fun y => ∃ H, y = some H ∧ g.serves H ∧ g.forest H) ∧
    (lottery g).mean (fun y => g.bill (y.getD ∅)) ≤ (33567/20000)*g.opt ∅ ∧
    (lottery g).consumes (Fintype.card E * need (Net.orderBound V E)) := by
  rw [lottery,ite_eq_left hg]
  split
  next he =>
    exact ⟨⟨_,rfl,pre_ok g hg (Orders.listed E)⟩,cheaper g hg (Orders.listed E) he,trivial⟩
  exact Orders.random_path _ hg
end R67.Solver
