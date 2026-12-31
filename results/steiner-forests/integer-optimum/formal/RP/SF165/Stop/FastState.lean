import RP.SF165.Stop.FastShop
import RP.SF165.Stop.State

/-! Reading declared old classes, their maximal-prize representatives,
and the available links of the current commercial graph. -/

namespace R65.Stop.Fast
noncomputable section
open QCode Finset R67 R67.Net Tempo.Joint
open scoped Classical
variable {I J : Type} {m : I → Tempo.Scale} {x : I → Tempo.Word} {y : J → Tempo.Word} {j : J → I}
  {V E D : I → Type}
  [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
  [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
  [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)]
  {g : ∀ i,Net (V i) (E i) (D i)} {P N F : ∀ i,Finset (E i)}
  {S U L : ∀ i,Finset (V i)} {p q : ∀ i,V i → ℚ}
  {a b c : I → ℚ} {u v : ∀ i,V i}

structure InHand (m : I → Tempo.Scale) (x : I → Tempo.Word)
    (d : ∀ i,Domain (V i) (E i) (D i)) : Prop where
  graph : Given m x (fun i => (d i).g)
  ids : Ready m x (fun i => (d i).ids)
  points : Ready m x (fun i => (d i).points)
  price : Ready m x (fun i => (d i).p)
  rank : Ready m x (fun i => (d i).rank)

namespace InHand
variable {d : ∀ i,Domain (V i) (E i) (D i)} (h : InHand m x d)
    {s : ∀ i,State (V i) (E i)}
include h


omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] in
theorem via (r : Refines m x y j) : InHand (m ∘ j) y (fun i => d (j i)) :=
  ⟨h.graph.via r,h.ids.via r,h.points.via r,h.price.via r,h.rank.via r⟩

omit [∀ i,DecidableEq (E i)] in
theorem contacts : Given m x (fun i => (d i).g.jobGraph) := by
  have hu := h.graph.points
  refine ⟨hu,hu.universeProd hu,h.graph.names,fun ⦃_ _ _⦄ _ _ hv => hv,
    h.graph.ask,fun ⦃_ _ _⦄ _ _ _ => Ready.fixed _ _ (0:ℚ),h.graph.codeV,?_⟩
  intro i
  change @QCode.codePair (V i) (V i) (d i).g.data.codeV (d i).g.data.codeV = _
  rw [h.graph.codeV]

theorem net : Given m x (fun i => (d i).net) := by
  have hu := h.graph.overlay
  refine ⟨hu.points,hu.edges,hu.names,hu.ends,hu.ask,?_,hu.codeV,hu.codeE⟩
  intro J j y r e he
  apply he.bySum
  · exact fun a _ hz ht => (h.graph.cost (r.comp a) _ hz).change fun i => by rw [ht];rfl
  exact fun _ _ _ ht => (Ready.fixed _ _ (0:ℚ)).change fun i => by rw [ht];rfl

theorem menu (hs : Ready m x s) :
    Ready m x (fun i => (d i).menu (s i)) := combine h.ids hs.proj2.proj1

omit [∀ i,DecidableEq (E i)] in
theorem who (hs : Ready m x s) (hv : Ready m x v) :
    Ready m x (fun i => (d i).who (s i) (v i)) := by
  have hh := hs.proj1.proj2.inter (h.contacts.block hs.proj2.proj1 hv)
  have hi := hh.serial
  exact hi.cheapest (f:=fun i w => 0-(d i).p w)
    (fun ⦃_ _ _⦄ r _ ha => (Ready.fixed _ _ (0:ℚ)).subRat
      ((h.graph.points.via r).readTable (h.price.via r) ha)) (hi.headOpt.fromOption hv)

omit [∀ i,DecidableEq (E i)] in
theorem roots (hs : Ready m x s) : Ready m x (fun i => (d i).roots (s i)) :=
  hs.proj1.proj2.image _ fun r _ hv _ => (h.via r).who (hs.via r) hv

omit [∀ i,DecidableEq (E i)] in
theorem shop (hs : Ready m x s) (t : ℕ) : Market m x (fun i => (d i).shop t (s i)) :=
  let hf := h.points.diff hs.proj1.proj2
  ⟨h.graph.points,(h.roots hs).union hf,hf,h.points,h.price,h.rank,
    Ready.fixed _ _ (decide (Cfg.m ≤ t)),Ready.fixed _ _ (scale (t+1))⟩

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] in
theorem start : Ready m x (fun i => (d i).start) :=
  ((Ready.vac m x E).zip (Ready.vac m x V)).zip ((Ready.vac m x (fun i => V i × V i)).zip h.price)

end InHand

end
end R65.Stop.Fast
