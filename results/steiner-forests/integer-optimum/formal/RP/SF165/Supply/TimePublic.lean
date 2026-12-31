import RP.SF165.Supply.TimeMenu

/-! Public caps, all legal one-name alternatives, and the finite
registration checks in the two joint time models. -/
namespace R65.Supply.Cost
noncomputable section
open Tempo (Scale Word)
open Tempo.Joint
open QCode Finset
open R67 hiding Net Menu Width Pouch center packSize prec Setup
open R65.Supply.Sale
open scoped Classical

variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i,V i} {e : ∀ i,E i} {d : ∀ i,D i}
    {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Menu (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}

open R65.Supply.Pins
variable {h : ∀ i,History (E i)} {s : ∀ i,Mask (D i) → ℚ}
    {K : ∀ i, Finset (Mask (D i))} {u : ∀ i,Mask (D i)}
    {R H : ∀ i, Finset (D i)} {Z : ∀ i, Finset (V i × V i)}
    {b₀ : ∀ i, ListOf (D i)}

theorem cash {p q : I → ℚ} (hp : Ready m x p) (hq : Ready m x q) (ht : Ready m x t) :
    Ready m x (fun i => R65.Supply.net (p i) (q i) (t i)) :=
  (Ready.fixed _ _ (0:ℚ)).ratMax ((((Ready.fixed _ _ Cfg.phys).mul hq).mul hp).subRat ht)

omit [∀ i,DecidableEq (D i)] in
theorem publicPrize (hh : Public m x g P h) (hs : CanCall m x s) (ht : Ready m x t) :
    CanCall m x (fun i => awards (g i) (P i) (h i) (s i) (t i)) :=
  fun ⦃_ _ _⦄ r a ha => cash ((hh.via r).exposure ha) (hs r a ha) (ht.via r)

omit [∀ i,DecidableEq (D i)] in
theorem cappedPrize (hh : Public m x g P h) (hs : CanCall m x s) (ht : Ready m x t) :
    CanCall m x (fun i => optional (g i) (P i) (h i) (s i) (t i)) :=
  fun ⦃_ _ _⦄ r a ha => cash ((hh.via r).exposure ha)
    ((Ready.fixed _ _ (2:ℚ)).ratMin (hs r a ha)) (ht.via r)

theorem alternatePrize (hh : Public m x g P h) (hs : CanCall m x s) (ht : Ready m x t) :
    CanCall m x (fun i => alternate (g i) (P i) (h i) (s i) (t i)) := by
  intro J j y r a ha
  have hy := (hh.via r).exposure ha
  have hl := (hh.via r).last ha
  have hv := (Ready.fixed _ _ (1:ℚ)).ratMin ((((Ready.fixed _ _ (2:ℚ)).mul hl).div hy).subRat
    (Ready.fixed _ _ 1))
  exact cash hy ((Ready.fixed _ _ 0).ratMax
    ((hs r a ha).subRat ((Ready.fixed _ _ Cfg.R).mul hv))) (ht.via r)

theorem makeTable (hh : Public m x g P h) (hs : CanCall m x s) (ht : Ready m x t)
    (hb : ListWord m x b₀) (full : Bool) :
    CanCall m x (fun i => R65.Supply.table (g i) (P i) (h i) (s i) (t i) (b₀ i) full) := by
  intro J j y r v hv
  apply makeMenu (hb.packet r v hv)
  · have hon := ((hh.via r).preferred hv).flag.and ((hs r v hv).ratLt
      (Ready.fixed _ _ Cfg.r))
    apply (((Judge.fixed _ _ (full=true)).and hon).ite ((hh.via r).words hv).serial (Ready.nil ..)).change
    intro i
    simp only [R65.Supply.table,flexible,R67.Net.activeD]
    split <;> rename_i hz <;> simp [hz]
  exact (Ready.fixed _ _ 0).ratMax
    (((cappedPrize hh hs ht) r v hv).subRat ((alternatePrize hh hs ht) r v hv))

omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] in
theorem liftServing (V : I → Type) [∀ i,QCode (V i)] {z : ∀ i, Menu (D i)}
    (hz : Ready m x z) :
    Ready m x (fun i => Pins.liftMenu (V i) (z i)) := by
  have hq := readMenu hz
  apply makeMenu
  · apply (rosterIndices m x).table
    intro J j y q v hv
    exact ((rosterIndices _ _).readTable (hq.proj1.via q) hv).left _
  · exact hq.proj2.proj1.map _ fun _ _ hd _ => hd.left _
  exact hq.proj2.proj2

theorem shelf (hh : Public m x g P h) (hs : CanCall m x s) (ht : Ready m x t)
    (hb : ListWord m x b₀) (full : Bool) :
    CanCall m x (fun i => Pins.shelf (g i) (P i) (h i) (s i) (t i) (b₀ i) full) :=
  fun ⦃_ j _⦄ r a ha => liftServing (fun i => V (j i)) (makeTable hh hs ht hb full r a ha)

omit [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (E i)] in
theorem important (hg : Given m x g) (hr : Ready m x R) :
    Ready m x (fun i => (g i).important (R i)) :=
  (hr.image _ (fun r a ha _ => (hg.ask r a ha).proj1)).union
    (hr.image _ (fun r a ha _ => (hg.ask r a ha).proj2))

omit [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (E i)] in
theorem wellFormed (hg : Given m x g) (relay : Bool) (hr : Ready m x R) (hh : Ready m x H)
    (hz : Ready m x Z) :
    Judge m x (fun i => WellFormed (g i) relay (R i) (H i) (Z i)) := by
  have hu := important hg hr
  have hc := hr.forAll (fun i d => d ∉ H i) (fun r _ hd _ => (hd.setMem (hh.via r)).neg)
  have hi := hz.forAll (fun i e => e.1 ∈ (g i).important (R i) ∧ e.2 ∈ (g i).important (R i))
    fun r _ he _ => (he.proj1.setMem (hu.via r)).and (he.proj2.setMem (hu.via r))
  have hi' : Ready m x (fun i => (R i).image (g i).ask) :=
    hr.image _ fun r a ha _ => hg.ask r a ha
  exact (hc.iff (fun i => disjoint_left.symm)).and
    (hi.and ((Judge.fixed _ _ (relay=false)).imp ((hh.eq (Ready.vac ..)).and (hz.eq hi'))))

omit [∀ i,DecidableEq (E i)] in
theorem screen (hg : Given m x g) (hr : Ready m x R) (hz : Ready m x Z)
    (hk : Ready m x K) (n : ℕ) (hc : ∀ i,(K i).card ≤ n) :
    Judge m x (fun i => Pins.screen (g i) (R i) (Z i) (K i) n) := by
  apply (hg.names.alphabet hk n hc).forAll
  intro J j y r z he _
  apply (((important hg hr).picks (2*n)).via r).forAll
  intro L l w q U hu _
  have hj := r.comp q
  have ha := (hg.via hj).signature hu
  have hh := (hz.via hj).forAll
    (fun i e => R67.Net.tag (U i) e.1 = R67.Net.tag (U i) e.2)
    (fun t _ hv _ => ((hu.via t).tag hv.proj1).eq ((hu.via t).tag hv.proj2))
  have hd := (hr.via hj).forAll (fun i d => z (l i) d=(g (j (l i))).sig (R67.Net.tag (U i)) d)
    (fun t _ hv _ =>
      let h := hg.names.via (hj.comp t)
      (h.readTable (he.via (q.comp t)) hv).eq (h.readTable (ha.via t) hv))
  exact hh.imp (hd.imp ((he.via q).eq (hg.emptyMask.via hj)))

theorem requests (hh : Public m x g P h) (relay : Bool) (n : ℕ) :
    Ready m x (fun i => Pins.requests (g i) (P i) (h i) relay n) := by
  have hg := hh.graph
  apply (((hg.names.picks n).productSet (hg.names.picks (2*n))).productSet
    (((hg.points.universeProd hg.points).picks (2*n)).productSet (hh.labels.picks n))).keep
  intro J j y r v hv he
  exact (wellFormed (hg.via r) relay hv.proj1.proj1 hv.proj1.proj2 hv.proj2.proj1).and
    (screen (hg.via r) hv.proj1.proj1 hv.proj2.proj1 hv.proj2.proj2 n (fun i =>
      (Parcel.in_picks.mp (mem_product.mp (mem_product.mp (he i)).2).2).2))

theorem register (hh : Public m x g P h) (ha : Ready m x H)
    (hk : Ready m x K) (n : ℕ) (hc : ∀ i,(K i).card≤n) :
    Ready m x (fun i => registered (g i) (P i) (h i) (H i) (K i)) := by
  have hv := hh.graph.names.alphabet hk n hc
  have hq := hh.labels.keep (fun i u => u ∈ Parcel.alphabet (K i)) (fun s _ hz _ => hz.setMem (hv.via s))
  apply (hh.graph.names.clear ha hq).change
  intro i
  ext u
  simp [Pins.registered,Parcel.complete,Parcel.clearBase,silentOn]

omit [∀ i,DecidableEq (V i)] in
theorem pool (hh : Public m x g P h) (hr : Ready m x R) (ha : Ready m x H)
    (hb : ListWord m x b₀) :
    Ready m x (fun i => Pins.pool (b₀ i) (R i) (H i)) := by
  apply (hh.graph.names.clear (hr.union ha) hb.openRows).change
  intro i
  ext z
  simp [Pins.pool,Parcel.clearBase,silentOn]

end
end R65.Supply.Cost
