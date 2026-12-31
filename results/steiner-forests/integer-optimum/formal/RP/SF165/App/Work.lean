import RP.SF165.App.Node
import RP.SF165.Sale.ActualSales
import RP.SF165.Ledger.BitAverages

namespace R65.App
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {b : Supply.ListOf D} {i j : Mask D} {d : D}
    {s w : Mask D → ℚ} {τ : ℚ}

variable [DecidableEq D] [QCode D] [QCode E] [QCode V] [Fintype E]
variable {A : Rate.Atlas} {x : Exposure} {S : Finset E} {hp : (g.labels P h).Nonempty}
variable {k : ℕ}

theorem visible (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty)
    (A : Rate.Atlas) (d : D) : Sale.Visible (Ledger.desk g P h hp) (Ledger.server A g P h hp d) := by
  constructor
  · intro s t he
    simp only [Ledger.server,Ledger.adjust_local (g:=g) (P:=P) (h:=h) he]
  · intro s t he i _
    simp only [Ledger.server,Ledger.adjust_local (g:=g) (P:=P) (h:=h) he]
  · intro s i hi
    exact Ledger.range_level A hh (Ledger.adjust_valid s) hi d

end
end R65.App

namespace R65.App.Cost
open Tempo (Scale Word)
open Tempo.Joint
open scoped Classical
noncomputable section
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)} {h : ∀ i,History (E i)}
    {b : ∀ i,Supply.ListOf (D i)} {u v : ∀ i,Mask (D i)} {d : ∀ i,D i}
    {s : ∀ i,Mask (D i) → ℚ}

abbrev Queries : Prop :=
  ∀ {I : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word}
    {g : ∀ i,Net (V i) (E i) (D i)} {P : ∀ i,Finset (E i)}
    {h : ∀ i,History (E i)} {d : ∀ i,D i} {s : ∀ i,Mask (D i) → ℚ} {t : I → ℚ},
    Tempo.Joint.Public m x g P h → Ready m x d → CanCall m x s → Ready m x t →
      (∀ i,(g i).Progress (P i) (g i).cost (h i)) →
      Ready m x (fun i => Supply.search (g i) (P i) (h i) (d i) (s i) (t i))

theorem access (A : Rate.Atlas) (test : Queries) (hh : Tempo.Joint.Public m x g P h)
    (hn : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (hp : ∀ i,((g i).labels (P i) (h i)).Nonempty) (hd : Ready m x d) :
    Access65 m x (fun i => Ledger.desk (g i) (P i) (h i) (hp i))
      (fun i => Ledger.server A (g i) (P i) (h i) (hp i) (d i)) := by
  have ht : Ready m x (fun i => (Ledger.desk (g i) (P i) (h i) (hp i)).tol) :=
    ((Ready.fixed _ _ Cfg.ε).mul (hh.labels.setSum _ fun r _ he _ =>
      (hh.via r).exposure he)).div hh.labels.card.coe
  refine ⟨hh.labels,?_,?_,?_⟩
  · intro J j y r u hu
    exact (hh.via r).preferred hu
  · intro J j y r s hs
    exact test (hh.via r) (hd.via r) (Ledger.Cost.normalize (hh.via r) hs) (ht.via r)
      (fun _ => hn _)
  · intro J j y r s hs
    exact Ledger.Cost.answer (hh.via r) A (hd.via r) (Ledger.Cost.normalize (hh.via r) hs)

theorem issued (A : Rate.Atlas) (test : Queries) (hh : Tempo.Joint.Public m x g P h)
    (hn : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (hp : ∀ i,((g i).labels (P i) (h i)).Nonempty) (hd : Ready m x d)
    (hs : Ready m x F) :
    Ready m x (fun i => Ledger.issued A (g i) (P i) (h i) (hp i) (d i) (F i)) := by
  have ho := access A test hh hn hp hd
  exact Ready.bindBook hs ((ho.run (fun i => visible (hn i) (hp i) A (d i))).salesBook
    ho.rounds.ready F)

end
end R65.App.Cost
