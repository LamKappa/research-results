import RP.Tempo.Clashes
namespace Tempo
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R85.Pack R85.Orders R85.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}


omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.initialFill (hm : Ready m x M) :
    Ready m x (fun i => Pack.init (M i).mass) :=
  hm.coordinates.table fun ⦃_ _ _⦄ r _ ha =>
    (hm.massAt r _ ha.proj2).div (Ready.fixed _ _ B₀)

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem Given.goods (hg : Given m x g) (hm : Ready m x M) (hz : Ready m x z) :
    Ready m x (fun i => Pack.goods ((M i).prices (g i)) (z i)) := by
  have he := hz.function hm.coordinates
  apply (Ready.fixed m x (univ:Finset Slot)).setSum
  intro J j y r a ha _
  apply (hm.papers.ids.via r).setSum
  intro K k w t b hb _
  let u := r.comp t
  exact ((hg.via u).bill (hm.bidAt u _ hb).bidFields.proj1).mul
    (he u _ ((ha.via t).zip hb))

theorem Public.interference (hh : Public m x g P h) (hm : Ready m x M)
    (hz : Ready m x z) :
    Ready m x (fun i => Pack.interference
      (Bid.collision (M i).bid ((g i).publicTime (P i) (h i))) (z i)) := by
  have he := hz.function hm.coordinates
  apply (Ready.fixed m x (univ:Finset Slot)).setSum
  intro J j y r a ha _
  apply (hm.papers.ids.via r).setSum
  intro K k w u b hb _
  apply (hm.papers.ids.via (r.comp u)).setSum
  intro L l x' v c hc _
  let k' := (r.comp u).comp v
  have ht := (hh.via k').collision (hm.via k') (hb.via v) hc
  have hq := he (r.comp u) _ ((ha.via u).zip hb)
  exact (ht.mul (hq.via v)).mul (he k' _ ((ha.via (u.comp v)).zip hc))

omit [(i : I) → DecidableEq (D i)] in
theorem Public.weightedRisk (hh : Public m x g P h) (hm : Ready m x M) (hz : Ready m x z) :
    Ready m x (fun i => ∑ σ ∈ (g i).labels (P i) (h i),
      (g i).publicTime (P i) (h i) σ * Pack.risk (M i).bid (M i).mass σ (z i)) :=
  hh.labels.setSum _ fun r _ hs _ =>
    ((hh.via r).exposure hs).mul ((hm.via r).risk hs (hz.via r))

theorem Public.objective (hh : Public m x g P h) (hm : Ready m x M) :
    CanCall m x (fun i => Orders.objective (M i).bid (M i).mass ((M i).prices (g i))
      ((g i).publicTime (P i) (h i)) ((g i).labels (P i) (h i))) := by
  intro J j y r z hz
  have hs := hh.via r
  have hb := hm.via r
  have h₁ := (Ready.fixed m y (R85.p*R85.unit)).mul (hs.graph.goods hb hz)
  have h₂ := (Ready.fixed m y (R85.J*R85.unit)).mul (hs.interference hb hz)
  exact (h₁.add h₂).add ((Ready.fixed m y (R85.J/(2*R85.eta))).mul (hs.weightedRisk hb hz))

theorem Public.rounded (hh : Public m x g P h) (hm : Ready m x M) :
    Ready m x (fun i => Orders.rounded (g i) (P i) (h i) (M i)) :=
  hm.coordinates.round (hh.objective hm) hm.initialFill

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.chosen (hm : Ready m x M) (hz : Ready m x z) (ht : Ready m x t) :
    Ready m x (fun i => Pack.chosen (z i) (t i)) :=
  hm.papers.ids.keep _ fun r _ ha _ =>
    ((hz.function hm.coordinates) r _ ((ht.via r).zip ha)).eq (Ready.fixed ..)

theorem Public.purchase (hh : Public m x g P h) (hm : Ready m x M)
    (ht : Ready m x t) :
    Ready m x (fun i => (Orders.menu (g i) (P i) (h i) (M i)).purchase (t i)) :=
  (hm.chosen (hh.rounded hm) ht).biUnion _ fun r _ ha _ =>
    (hm.bidAt r _ ha).bidFields.proj1
end Tempo
