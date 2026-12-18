import RP.SF85.PaidEverywhere
namespace R85
noncomputable section
open Finset
open Era Season
open scoped Classical

namespace Era.Season.Scene
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype D]
  [DecidableEq D] [Fintype E]

/-- The size of every table is a fixed expression in the sweep parameters. -/
def fixed (_ : Unit := ()) : Setup := Docket.parameters Sweep.seats (quotaFor Sweep.seats)

theorem actual_size (n : ℕ) :
    room (Docket.parameters n (quotaFor n)) ∧
    (Docket.parameters n (quotaFor n)).C.lamp.M=Docket.rangePrice :=
  ⟨le_rfl,rfl⟩

theorem meets : room fixed ∧ supports fixed :=
  ⟨(actual_size _).1,le_rfl,(actual_size _).2⟩

theorem universal (g : Net V E D) {cfg : Setup} (hcfg : room cfg) : Uniform cfg g := by
  intro P F h Y T tune a s τ v K hK hitems hbudget _ _
  exact v.settled hcfg (tier_space hK hbudget).2.1 (v.ready hK hitems hbudget)

theorem all_tests [QCode D] [QCode E] (g : Net V E D) (es : List E) : (fixed ()).tested g es :=
  assessed meets.2 (universal g meets.1) es
end Era.Season.Scene

namespace Orders
open Era.Season.Scene Net
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] [QCode V] [QCode D] [QCode E] [Fintype E] {g : Net V E D} {es : List E}

def row (g : Net V E D) (es : List E) : Front E D := (fixed ()).market g es

theorem valid (hg : g.possible) (hall : ∀ i,i ∈ es) :
    Front.Valid (row g es) g es := (all_tests g es).works hg hall

theorem uniform (hg : g.possible) (hall : ∀ i,i ∈ es) :
    let Q := row g es
    let z := (Front.randomized Q g es).totalRandom g es
    (∀ H, g.serves H → LP.projection Q g es (paidBits H)) ∧
    (∃ H, (Front.deterministic Q g es).solvesWith g es = some H ∧
      g.serves H ∧ g.forest H ∧ g.opt ∅ ∈ LP.costs Q g es ∧ g.opt ∅ ≤ g.bill H ∧
      ∀ c ∈ LP.costs Q g es, g.bill H ≤ (3377/2000)*c) ∧
    z.always (fun x => ∃ H, x = some H ∧ g.serves H ∧ g.forest H) ∧
    z.mean (fun x => g.bill (x.getD ∅)) ≤ (3377/2000)*g.opt ∅ :=
  Setup.consequence (all_tests g es) hg hall
end Orders

end
end R85
