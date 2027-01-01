import RP.SF165LP.Emit
import RP.SF165LP.Inputs
import RP.SF165LP.MeanReady

/-! Build the matrix from the graph, without observing the solver's returned cost. -/
namespace R65.Journal
noncomputable section
open QCode Finset R67 R67.Net Tempo.Joint
open scoped Classical

variable {I : Type} {m : I → Tempo.Scale} {x : I → Tempo.Word}
    {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {g : ∀ i, Net (V i) (E i) (D i)} {P : ∀ i, Finset (E i)}

theorem ledger_ready (hg : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => ledger (g i) (P i)) := by
  apply (App.Cost.needed hg hp).branch
  · intro J j y r he
    let _ : ∀ i,Nonempty (D (j i)) := fun i => (R65.Public.nonempty (he i).2.2).1
    have hh := (hg.via r).ordinaryData (hp.via r)
    have hd : Ready (m ∘ j) y (fun i => App.index (he i)) :=
      Tempo.Joint.Public.namesAvailable (hg.via r)
    exact (App.Cost.issued Rate.p3 App.allQueries hh (fun i => App.step (he i))
      (fun i => App.required (he i)) hd (Ready.vac (m ∘ j) y (fun i => E (j i)))).change
      fun i => by rw [ledger,dite_eq_left (he i)]
  intro J j y r he
  have ht : Ready (m ∘ j) y (fun i => Pricing.book (D:=D (j i)) (∅ : Finset (E (j i))) [] 1) :=
    Ready.bindBook (Ready.vac ..) (emptyBook _ _ _ _)
  exact ht.change fun i => by rw [ledger,dite_eq_right (he i)]

theorem public_book (hg : Given m x g) :
    CanCall m x (fun i => ledger (g i)) :=
  fun ⦃_ _ _⦄ r _ hp => ledger_ready (hg.via r) hp

omit [∀ i, DecidableEq (D i)] in
theorem public_mean (hg : Given m x g) :
    CanCall m x (fun i => avg (g i)) :=
  fun ⦃_ _ _⦄ r _ hp => mean_ready ((hg.via r).ordinaryData hp) App.span

theorem matrix_ready (hg : Given m x g) :
    Ready m x (fun i => program (g i)) :=
  emit_ready hg (public_book hg) (public_mean hg) (R65.depth Sale.M)

end
end R65.Journal

