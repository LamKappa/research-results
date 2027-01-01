import RP.SF165LP.Orders
import RP.SF165LP.Certified
namespace R65.Journal
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [DecidableEq D]
  [QCode V] [QCode E] [QCode D] {g : Net V E D} {P F : Finset E}


theorem compare (cert : App.Funds Rate.p3) (hg : g.possible) :
    Comparison g (ledger g) (avg g) (Orders.order E) (App.offer Rate.p3 App.span g) := by
  have aux (P) (hp : g.free ⊆ P) (hn : ¬g.serves P) :
      g.bill (App.halt g P (App.ordinary g P) App.span) ≤ avg g P ∧
      Sale.Local (ledger g P) g P (R67.LP.y g (Orders.order E) P)
        (g.ordinaryY (Orders.order E) P) := by
    obtain ⟨F,hF,_⟩ := g.optimal_minimal hg P
    have h := joint_terms cert ⟨hg,hp,hn⟩ hF
    exact ⟨h.1,h.2.1⟩
  refine ⟨hg,Orders.listed E,?_,?_,?_,fun P hp hn => (aux P hp hn).2,
    fun _ _ hp hn hf => (joint_terms cert ⟨hg,hp,hn⟩ hf).2.2⟩
  · intro P hs
    rw [App.offer,dite_eq_right (show ¬App.Request g P from fun h => h.2.2 hs)]
    exact sum_empty
  · intro P hp hn
    rw [App.halts (show App.Request g P from ⟨hg,hp,hn⟩)]
    exact (aux P hp hn).1
  · intro P hp hn t
    have hr : App.Request g P := ⟨hg,hp,hn⟩
    exact same_slots hr t

end
end R65.Journal

