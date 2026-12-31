import RP.SF167.LiftedChecks
namespace Tempo.Joint
open scoped Classical
noncomputable section
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a c : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Parcel
open R67.Lift
variable {N : I → Type} [∀ i,QCode (N i)] [∀ i,Fintype (N i)]
  {σ : ∀ i,N i → Mask (D i)} {t : ∀ i,Arc (E i) (D i) (N i)} {k : ∀ i,Chord (E i) (N i)}
  {z : ∀ i,Guess (V i) (E i) (N i)}

set_option maxHeartbeats 80000 in
theorem Given.accepts (hg : Given m x g) (hp : Ready m x P)
    (hn : Ready m x (fun i => (univ:Finset (N i)))) (hc : ∀ i,Fintype.card (N i)≤3)
    (hs : CanCall m x σ) (hz : Ready m x z) :
    Judge m x (fun i => Lift.check (g i) (P i) (σ i) (z i)) := by
  have hg' := hg.lifted hp hn hc hs
  have ht := hz.proj1.image (fun _ => Lift.test)
    (fun r _ hu _ => (hn.via r).minusVec hu.proj2.proj1 hu.proj2.proj2)
  exact (hn.spans hc hg.names hs ht).and (hg'.doTasks hz.proj1 (hg'.few hz.proj2))

set_option maxHeartbeats 80000 in
theorem Given.project (hg : Given m x g) (hp : Ready m x P)
    (hn : Ready m x (fun i => (univ:Finset (N i)))) (hc : ∀ i,Fintype.card (N i)≤3)
    (hs : CanCall m x σ) (hz : Ready m x z) :
    Ready m x (fun i => Lift.project (g i) (P i) (σ i) (z i)) := by
  have hh := (hg.lifted hp hn hc hs).few hz.proj2
  have ht := hz.proj1.image (fun _ => Prod.fst) (fun _ _ ha _ => ha.proj1)
  exact (hh.biUnion _ (fun r _ he _ => (hp.via r).tollEdge he)).union (ht.diff hp)

set_option maxHeartbeats 80000 in
theorem Given.liftMenu (hg : Given m x g) (hp : Ready m x P)
    (hn : Ready m x (fun i => (univ:Finset (N i)))) (hc : ∀ i,Fintype.card (N i)≤3)
    (hs : CanCall m x σ) :
    Ready m x (fun i => Lift.menu (g i) (P i) (σ i)) := by
  have ht := (hg.guesses hn hc).keep (fun i => Lift.check (g i) (P i) (σ i))
    (fun r _ hz _ => (hg.via r).accepts (hp.via r) (hn.via r) (fun _ => hc _) (hs.via r) hz)
  exact ht.image _ (fun r _ hz _ => (hg.via r).project (hp.via r) (hn.via r)
    (fun _ => hc _) (hs.via r) hz)

theorem Public.rankMenu (hh : Public m x g P h) :
    Ready m x (fun i => Pricing.candidates (g i) (P i) (h i)) := by
  apply (hh.labels.picks 3).biUnion
  intro J j y r K hk he
  have hv (i) : Fintype.card (↥(K i))≤3 := by
    rw [Fintype.card_coe]
    exact (Parcel.in_picks.mp (he i)).2
  have hq := (hh.graph.via r).liftMenu (hh.prior.via r) hk.members hv
    (σ:=fun i => Pricing.key (K i)) (fun ⦃_ _ _⦄ _ _ h => h.coerce)
  exact hq.image _ fun t _ hx _ => (hk.via t).zip hx

end
end Tempo.Joint
