import RP.SF85.PublicSize
namespace R85.Orders
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq D] [QCode V] [QCode E] [QCode D] [Fintype D] [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V] {g : Net V E D} {es : List E} {P F : Finset E}
    {f : Mask D → D} {h : History E}


theorem size (hg : g.possible) (hall : ∀ e,e ∈ es) (P : Finset E) :
    (row g es P).count ≤ Net.orderBound V E := by
  rw [row,(Era.Season.Scene.fixed ()).market_eq hg hall]
  unfold Net.ordered Net.book
  split
  next hp =>
    change (g.purchases P (g.ordinary es P) hp _).length ≤ _
    exact Rates.Desk.ledger_size (g.counter P (g.ordinary es P) hp) _
      (g.labels P (g.ordinary es P)).serial (fun _ hi => mem_serial.mpr hi) (g.labels_bound _ _)
  exact Nat.zero_le _

end
end R85.Orders
