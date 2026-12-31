import RP.SF165.Supply.Rank
import RP.SF167.SaleTime

/-! Polynomial-time implementation in the simultaneous unit/bit model.
The lift dimension is bounded by the chosen fixed k, with no dependence
on the size of any graph. Adapted from R67 LiftedTable to SaleTime. -/
namespace R65.Supply.Cost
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
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a c : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Parcel
open R67.Lift
section
variable {N : I → Type} [∀ i,QCode (N i)] [∀ i,Fintype (N i)] [∀ i,DecidableEq (N i)]
  {σ : ∀ i,N i → Mask (D i)} {t : ∀ i,Arc (E i) (D i) (N i)} {k : ∀ i,Chord (E i) (N i)}
  {z : ∀ i,Guess (V i) (E i) (N i)}


variable {bound : ℕ}
theorem lifted (hg : Given m x g) (hp : Ready m x P)
    (hn : Ready m x (fun i => (univ:Finset (N i)))) (hc : ∀ i,Fintype.card (N i)≤bound)
    (hs : CanCall m x σ) :
    Given m x (fun i => Lift.lift (g i) (P i) (σ i)) := by
  have ht := hn.bitsAll bound hc
  refine ⟨hg.points.pairSpace ht,(hg.edges.universeSum hg.names).pairSpace ht,
    hg.edges.pairSpace (ht.pairSpace ht),?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · intro J j y r e he
    exact Ready.liftedEnds (hg.via r) (hn.via r) (hs.via r) he
  · intro J j y r d hd
    have hx := hg.ends r _ hd.proj1
    exact (hx.proj1.zip hd.proj2.proj1).zip (hx.proj2.zip hd.proj2.proj2)
  intro J j y r e he
  exact Ready.liftedPrice (hg.via r) (hp.via r) he

theorem spans {L : ∀ i, Finset (Mask (N i))}
    (hn : Ready m x (fun i => (univ:Finset (N i)))) (hc : ∀ i,Fintype.card (N i)≤bound)
    (hD : Ready m x (fun i => (univ:Finset (D i)))) (hs : CanCall m x σ)
    (hl : Ready m x L) :
    Judge m x (fun i => Lift.generates (σ i) (L i)) := by
  apply (hn.bitsAll bound hc).forFull
  intro J j y r w hw
  apply Judge.imp
  · apply (hl.via r).forAll
    intro K k z t v hv _
    exact ((hn.via (r.comp t)).dual hv (hw.via t)).eq (Ready.fixed _ _ 0)
  apply (hD.via r).forFull
  intro K k z t d hd
  have hq := r.comp t
  have ht := (hn.via hq).liftColumn (hD.via hq) (hs.via hq) hd
  exact ((hn.via hq).dual ht (hw.via t)).eq (Ready.fixed _ _ 0)

omit [∀ i,DecidableEq (N i)] [∀ i,DecidableEq (D i)] in
theorem guesses (hg : Given m x g)
    (hn : Ready m x (fun i => (univ:Finset (N i)))) (hc : ∀ i,Fintype.card (N i)≤bound) :
    Ready m x (fun i => allGuesses (V i) (E i) (N i)) := by
  have ha := hn.bitsAll bound hc
  have hi := hg.edges.pairSpace (ha.pairSpace ha)
  have hv := hg.points.pairSpace ha
  have ht := hn.totalCount.ready
  have hs := hi.variablePicks bound ht hc
  have h₀ : Ready m x (fun i => 4*Fintype.card (N i)) :=
    (Ready.fixed m x (4:ℕ)).mulNat ht
  have hw := (hv.pairSpace hv).variablePicks (4*bound) h₀ (fun i => Nat.mul_le_mul_left 4 (hc i))
  exact hs.productSet hw


end
variable {bound : ℕ}
variable {N : I → Type} [∀ i,QCode (N i)] [∀ i,Fintype (N i)]
  {σ : ∀ i,N i → Mask (D i)} {t : ∀ i,Arc (E i) (D i) (N i)} {k : ∀ i,Chord (E i) (N i)}
  {z : ∀ i,Guess (V i) (E i) (N i)}

set_option maxHeartbeats 300000 in
theorem accepts (hg : Given m x g) (hp : Ready m x P)
    (hn : Ready m x (fun i => (univ:Finset (N i)))) (hc : ∀ i,Fintype.card (N i)≤bound)
    (hs : CanCall m x σ) (hz : Ready m x z) :
    Judge m x (fun i => Lift.check (g i) (P i) (σ i) (z i)) := by
  have hg' := lifted hg hp hn hc hs
  have ht := hz.proj1.image (fun _ => Lift.test)
    (fun r _ hu _ => (hn.via r).minusVec hu.proj2.proj1 hu.proj2.proj2)
  exact (spans hn hc hg.names hs ht).and (hg'.doTasks hz.proj1 (hg'.few hz.proj2))

set_option maxHeartbeats 300000 in
theorem project (hg : Given m x g) (hp : Ready m x P)
    (hn : Ready m x (fun i => (univ:Finset (N i)))) (hc : ∀ i,Fintype.card (N i)≤bound)
    (hs : CanCall m x σ) (hz : Ready m x z) :
    Ready m x (fun i => Lift.project (g i) (P i) (σ i) (z i)) := by
  have hh := (lifted hg hp hn hc hs).few hz.proj2
  have ht := hz.proj1.image (fun _ => Prod.fst) (fun _ _ ha _ => ha.proj1)
  exact (hh.biUnion _ (fun r _ he _ => (hp.via r).tollEdge he)).union (ht.diff hp)

set_option maxHeartbeats 300000 in
theorem liftMenu (hg : Given m x g) (hp : Ready m x P)
    (hn : Ready m x (fun i => (univ:Finset (N i)))) (hc : ∀ i,Fintype.card (N i)≤bound)
    (hs : CanCall m x σ) :
    Ready m x (fun i => Lift.menu (g i) (P i) (σ i)) := by
  have ht := (guesses hg hn hc).keep (fun i => Lift.check (g i) (P i) (σ i))
    (fun r _ hz _ => accepts (hg.via r) (hp.via r) (hn.via r) (fun _ => hc _) (hs.via r) hz)
  exact ht.image _ (fun r _ hz _ => project (hg.via r) (hp.via r) (hn.via r)
    (fun _ => hc _) (hs.via r) hz)

theorem rankMenu (bound : ℕ) (hh : Public m x g P h) :
    Ready m x (fun i => candidates (g i) (P i) (h i) bound) := by
  apply (hh.labels.picks bound).biUnion
  intro J j y r K hk he
  have hv (i) : Fintype.card (↥(K i))≤bound := by
    rw [Fintype.card_coe]
    exact (Parcel.in_picks.mp (he i)).2
  have hq := liftMenu (hh.graph.via r) (hh.prior.via r) hk.members hv
    (σ:=fun i => Pricing.key (K i)) (fun ⦃_ _ _⦄ _ _ h => h.coerce)
  exact hq.image _ fun t _ hx _ => (hk.via t).zip hx


variable {K : ∀ i, Finset (Mask (D i))} {w : ∀ i,Mask (D i) → ℚ} {ρ : I → ℚ}

theorem prizes (hh : Public m x g P h) (hs : CanCall m x w) (hk : Ready m x K)
    (hc : ∀ i,(K i).card ≤ bound) :
    Ready m x (fun i => rankPrizes (g i) (P i) (h i) (w i) (K i)) := by
  have ha := hh.graph.names.alphabet hk bound hc
  apply hh.labels.keep
  intro J j y r u hu _
  exact ((hu.setMem (ha.via r)).iff (fun _ => Parcel.in_alphabet)).and
    ((Ready.fixed _ _ 0).ratLt (hs r u hu))

theorem eligibleOrders (hh : Public m x g P h) (hs : CanCall m x w) (hp : Ready m x ρ)
    (bound : ℕ) :
    Ready m x (fun i => contenders (g i) (P i) (h i) (ρ i) (w i) bound) := by
  apply (rankMenu bound hh).keep
  intro J j y r k hk he
  have hl := prizes (hh.via r) (hs.via r) hk.proj1 (bound:=bound)
    (fun i => ((in_menu ..).mp (he i)).2.1)
  exact ((hp.via r).mul ((hh.graph.via r).bill hk.proj2)).ratLt
    (hl.setSum _ fun t _ hv _ => hs (r.comp t) _ hv)

theorem rankSale (hh : Public m x g P h) (hs : CanCall m x w) (hp : Ready m x ρ)
    (bound : ℕ) :
    Ready m x (fun i => rankSearch (g i) (P i) (h i) (ρ i) (w i) bound) := by
  apply (eligibleOrders hh hs hp bound).serial.headOpt.mapOpt
  intro J j y r a ha he
  have hk := prizes (hh.via r) (hs.via r) ha.proj1 (bound:=bound)
    (fun i => ((in_menu ..).mp (mem_filter.mp
      (mem_serial.mp (List.mem_of_mem_head? (he i)))).1).2.1)
  have hg := hh.graph.via r
  exact (ha.proj2.bid (hg.compressed (hh.prior.via r) ha.proj2) hk).zip
    (hk.zip (hg.bill ha.proj2))

end
end R65.Supply.Cost
