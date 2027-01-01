import RP.SF165LP.Base
import RP.SF165LP.Mean
import RP.SF165.App.Concrete
import RP.SF165LP.MatrixDefs

/-!
Public input to the linear program. The empty stop field is intentional.
The prices and child sets do not use a cheapest replay or its cost.
-/
namespace R65.Journal
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [DecidableEq D] [QCode V] [QCode E] [QCode D]

def ledger (g : Net V E D) : R67.Front E D := fun P =>
  if h : App.Request g P then
    Ledger.issued Rate.p3 g P (App.ordinary g P) (App.required h) (App.index h) ∅
  else Pricing.book ∅ [] 1

def avg (g : Net V E D) (P : Finset E) : ℚ := mean g P (App.ordinary g P) App.span

def capacities (g : Net V E D) :=
  projection g (ledger g) (avg g) (Orders.order E) (R65.depth Sale.M)

def program (g : Net V E D) : R67.Matrix.Problem E D :=
  matrix g (ledger g) (avg g) (Orders.order E) (R65.depth Sale.M)

def system (s : Tempo.Source.Sheet) := program s.a.core

end
end R65.Journal

