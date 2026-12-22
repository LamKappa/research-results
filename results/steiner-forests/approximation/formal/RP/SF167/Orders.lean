import RP.SF167.PublicSize
namespace R67.Orders
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq D] [QCode V] [QCode E] [QCode D] [Fintype D] [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V] {g : Net V E D} {es : List E} {P F : Finset E}
    {f : Mask D → D} {h : History E}


theorem size (hg : g.possible) (hall : ∀ e,e ∈ es) (P : Finset E) :
    (row g es P).count ≤ Net.orderBound V E := by
  rw [row,(Era.Season.Scene.settings ()).market_eq Price.Tables.certified hg hall]
  unfold Net.ordered Net.book
  split
  next hp =>
    exact Auction.Desk.length_bound (Pricing.desk g P (g.ordinary es P) hp) _
      (g.labels_bound _ _)
  exact Nat.zero_le _

end
end R67.Orders
