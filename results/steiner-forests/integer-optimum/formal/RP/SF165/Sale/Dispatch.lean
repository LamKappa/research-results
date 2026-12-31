/- C21 adaptation of RP/SF167/SyncSolve.lean, SHA-256 2c37cbd5a19ca07064d4a23b2b81efc6faa12f0ebfaa08ce06c7b8c547f3c2cf. -/
import RP.SF165.Sale.Clashes

namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Net
open R65.Sale.Pack
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → R65.Sale.Slot}
    {z : ∀ i,R65.Sale.Pack.Table (Fin (M i).count)} {c : I → ℚ}
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.initialFill65 (hm : Ready m x M) :
    Ready m x (fun i => R65.Sale.Pack.init (M i).mass) :=
  hm.coordinates65.table fun ⦃_ _ _⦄ r _ ha =>
    (hm.massAt r _ ha.proj2).div (Ready.fixed _ _ R65.Sale.B₀)
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem Given.goods65 (hg : Given m x g) (hm : Ready m x M) (hz : Ready m x z) :
    Ready m x (fun i => R65.Sale.Pack.goods ((M i).prices (g i)) (z i)) := by
  have he := hz.function hm.coordinates65
  apply (Ready.fixed m x (univ:Finset R65.Sale.Slot)).setSum
  intro J j y r a ha _
  apply (hm.papers.ids.via r).setSum
  intro K k w t b hb _
  let u := r.comp t
  exact ((hg.via u).bill (hm.bidAt u _ hb).bidFields.proj1).mul
    (he u _ ((ha.via t).zip hb))

theorem Public.interference65 (hh : Public m x g P h) (hm : Ready m x M)
    (hz : Ready m x z) :
    Ready m x (fun i => R65.Sale.Pack.interference
      (Bid.collision (M i).bid (fun u => R65.Sale.refundCap*(g i).publicTime (P i) (h i) u)) (z i)) := by
  have he := hz.function hm.coordinates65
  apply (Ready.fixed m x (univ:Finset R65.Sale.Slot)).setSum
  intro J j y r a ha _
  apply (hm.papers.ids.via r).setSum
  intro K k w u b hb _
  apply (hm.papers.ids.via (r.comp u)).setSum
  intro L l x' v c hc _
  let k' := (r.comp u).comp v
  have ht := (hh.via k').collision65 (hm.via k') (hb.via v) hc
  have hq := he (r.comp u) _ ((ha.via u).zip hb)
  exact (ht.mul (hq.via v)).mul (he k' _ ((ha.via (u.comp v)).zip hc))
omit [(i : I) → DecidableEq (D i)] in
theorem Public.weightedRisk65 (hh : Public m x g P h) (hm : Ready m x M) (hz : Ready m x z) :
    Ready m x (fun i => ∑ σ ∈ (g i).labels (P i) (h i),
      R65.Sale.refundCap*(g i).publicTime (P i) (h i) σ * R65.Sale.Pack.risk (M i).bid (M i).mass σ (z i)) :=
  hh.labels.setSum _ fun r _ hs _ =>
    ((Ready.fixed _ _ R65.Sale.refundCap).mul ((hh.via r).exposure hs)).mul ((hm.via r).risk65 hs (hz.via r))

theorem Public.objective65 (hh : Public m x g P h) (hm : Ready m x M) :
    CanCall m x (fun i => R65.Sale.objective (M i).bid (M i).mass ((M i).prices (g i))
      ((g i).publicTime (P i) (h i)) ((g i).labels (P i) (h i))) := by
  intro J j y r z hz
  have hs := hh.via r
  have hb := hm.via r
  have h₁ := (Ready.fixed (m ∘ j) y (R65.Sale.p*R65.Sale.unit)).mul (hs.graph.goods65 hb hz)
  have h₂ := (Ready.fixed (m ∘ j) y (R65.Sale.J*R65.Sale.unit)).mul (hs.interference65 hb hz)
  exact (h₁.add h₂).add ((Ready.fixed (m ∘ j) y (R65.Sale.J/(2*R65.Sale.eta))).mul (hs.weightedRisk65 hb hz))

theorem Public.rounded65 (hh : Public m x g P h) (hm : Ready m x M) :
    Ready m x (fun i => R65.Sale.rounded (g i) (P i) (h i) (M i)) :=
  hm.coordinates65.round (hh.objective65 hm) hm.initialFill65
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.chosen65 (hm : Ready m x M) (hz : Ready m x z) (ht : Ready m x t) :
    Ready m x (fun i => R65.Sale.Pack.chosen (z i) (t i)) :=
  hm.papers.ids.keep _ fun r _ ha _ =>
    ((hz.function hm.coordinates65) r _ ((ht.via r).zip ha)).eq (Ready.fixed ..)

theorem Public.purchase65 (hh : Public m x g P h) (hm : Ready m x M)
    (ht : Ready m x t) :
    Ready m x (fun i => (R65.Sale.combine (M i) (g i) ((g i).publicTime (P i) (h i))).take (t i)) :=
  by
    have hr := (hh.rounded65 hm).change (fun _ => R65.Sale.same_round ..)
    exact (hm.chosen65 hr ht).biUnion _ fun r _ ha _ => (hm.bidAt r _ ha).bidFields.proj1
end Tempo.Joint

