import RP.SF167.MixedLedger
import RP.SF167.ActualPanel
import RP.SF167.PriceTable

namespace R67
noncomputable section
open Finset
open scoped Classical
open Era.Season.Scene

namespace Orders
open Net
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] [QCode V] [QCode D] [QCode E] [Fintype E] {g : Net V E D} {es : List E}

def row (g : Net V E D) (es : List E) : Front E D := (settings ()).market Price.Tables.certified g es

theorem valid (hg : g.possible) (hall : ∀ i,i ∈ es) :
    Front.Valid (row g es) g es := front_valid admissible (all_paid g _ _) hg hall

theorem uniform (hg : g.possible) (hall : ∀ i,i ∈ es) :
    let Q := row g es
    let z := (Front.randomized Q g es).totalRandom g es
    (∀ H, g.serves H → LP.projection Q g es (paidBits H)) ∧
    (∃ H, (Front.deterministic Q g es).solvesWith g es = some H ∧
      g.serves H ∧ g.forest H ∧ g.opt ∅ ∈ LP.costs Q g es ∧ g.opt ∅ ≤ g.bill H ∧
      ∀ c ∈ LP.costs Q g es, g.bill H ≤ (33567/20000)*c) ∧
    z.always (fun x => ∃ H, x = some H ∧ g.serves H ∧ g.forest H) ∧
    z.mean (fun x => g.bill (x.getD ∅)) ≤ (33567/20000)*g.opt ∅ := by
  have hb := valid hg hall
  exact ⟨fun _ h => LP.all_integers hall hb h,LP.all_points hg hall hb,
    Front.random_delivery _ _ _ hg hall hb⟩
end Orders
end
end R67
