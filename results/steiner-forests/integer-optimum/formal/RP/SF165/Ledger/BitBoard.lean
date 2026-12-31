import RP.SF165.Ledger.Implications
import RP.SF165.Joint.TimeResponse
import RP.SF165.Supply.RosterTime
import RP.SF167.ReadBoard

namespace R65.Ledger.Cost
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
variable (hh : Tempo.Joint.Public m x g P h)
include hh

theorem sizableCheck (t : ℚ) (hu : Ready m x u) (hv : Ready m x v) :
    Judge m x (fun i => sizable (g i) (P i) (h i) t (u i) (v i)) :=
  ((hv.ne hu).and ((hh.words hv).sub (hh.words hu))).and
    (((Ready.fixed _ _ t).mul (hh.last hv)).ratLe (hh.exposure hv))

theorem seen (hb : Supply.Cost.ListWord m x b)
    (hu : Ready m x u) (hv : Ready m x v) :
    Judge m x (fun i => arc (g i) (P i) (h i) (b i) (u i) (v i)) := by
  have hp : Judge m x (fun i => listArc (b i) (u i) (v i)) :=
    (Supply.Cost.contents (hb.packet.atValue hu)).anyOf (fun i d => v i d ≠ 0)
      (fun ⦃_ _ _⦄ r _ hd _ => ((hh.graph.names.via r).readTable
        (hv.via r) hd).ne (Ready.fixed _ _ 0))
  have hc : Ready m x (fun i => subs (g i) (P i) (h i) (u i)) :=
    hh.labels.keep _ (fun r _ hz _ => sizableCheck (hh.via r) Cfg.ε (hu.via r) hz)
  exact (hu.eq hv).or ((sizableCheck hh Cfg.δ hu hv).or
    ((hu.setMem hb.openRows).and (hp.or
      ((hc.card.natLe (Ready.fixed _ _ maxSubs)).and (hv.setMem hc)))))

theorem link (hb : Supply.Cost.ListWord m x b) (hs : CanCall m x s) :
    FastMarket m x (fun i => board (g i) (P i) (h i) (b i) (s i)) := by
  refine ⟨⟨hh.labels.members,?_⟩,?_,?_,?_,?_,?_⟩
  · intro J j y r a z ha hz
    exact seen (hh.via r) (hb.via r) ha.coerce hz.coerce
  · intro J j y r u hu
    exact hs r _ hu.coerce
  · intro J j y r u hu
    exact (hu.coerce.setMem (hb.openRows.via r)).neg.bit
  · intro J j y r u hu
    exact (hh.via r).preferred hu.coerce
  · intro J j y r u hu
    have ht := hh.via r
    exact (Ready.fixed _ _ (1:ℚ)).ratMin
      ((((Ready.fixed _ _ (2:ℚ)).mul (ht.last hu.coerce)).div
        (ht.exposure hu.coerce)).subRat (Ready.fixed _ _ 1))
  · intro J j y r u hu
    exact (hh.via r).exposure hu.coerce

omit [∀ i,DecidableEq (D i)] in
theorem normalize (hs : CanCall m x s) :
    CanCall m x (fun i => adjust (g i) (P i) (h i) (s i)) := by
  intro J j y r u hu
  exact (hu.setMem (hh.labels.via r)).ite ((Ready.fixed _ _ (0:ℚ)).ratMax
    ((Ready.fixed _ _ Cfg.R).ratMin (hs r u hu))) (Ready.fixed _ _ (0:ℚ))

end
end R65.Ledger.Cost
