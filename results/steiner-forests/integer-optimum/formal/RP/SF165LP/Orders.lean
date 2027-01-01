import RP.SF165LP.Inputs

namespace R65.Journal
noncomputable section
open R67 R67.Net Finset
open scoped Classical

/-- The field for the stop answer does not enter any slot or purchase. -/
theorem stop_irrelevant {V E D : Type} [DecidableEq E] [Fintype D] (g : Net V E D)
    (S : Finset E) (xs : List (Pricing.Order E D)) (r : ℕ)
    (y : Mask D → ℚ) (t : Sale.Slot) :
    (Sale.combine (Pricing.book S xs r) g y).take t =
      (Sale.receipt (Pricing.book ∅ xs r) g y t).buy := by
  rw [Sale.receipt,Bid.secure_buy]
  rfl

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [DecidableEq D]
  [QCode V] [QCode E] [QCode D] {g : Net V E D} {P : Finset E}

/-- Each proposed edge set has the exact indices used in the recurrence. -/
theorem same_slots (hr : App.Request g P) (t : Sale.Slot) :
    (App.offer Rate.p3 App.span g P).take t =
      (invoice g (ledger g) (Orders.order E) P t).buy := by
  rw [App.assigned hr,invoice,ledger,dite_eq_left hr]
  exact stop_irrelevant g (App.halt g P (App.ordinary g P) App.span)
    ((Ledger.desk g P (App.ordinary g P) (App.required hr)).sales
      (Ledger.server Rate.p3 g P (App.ordinary g P) (App.required hr) (App.index hr)))
    (Ledger.desk g P (App.ordinary g P) (App.required hr)).rounds
    (g.publicTime P (App.ordinary g P)) t
end
end R65.Journal

