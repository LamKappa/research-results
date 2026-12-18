import RP.Tempo.FlowMatrix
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

open R85.Matrix
variable {A : ∀ i,Finset (Fin (M i).count)} {l : ∀ i,V i → Bit}
    {front : ∀ i,R85.Front (E i) (D i)}
    {rows : ∀ i,R85.Matrix.Rows (R85.Matrix.Id (E i) (D i))}


namespace Given
variable (hg : Given m x g)
include hg

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem safe (hm : Ready m x M) (ha : Ready m x A) (hu : Ready m x u) :
    Ready m x (fun i => Bid.safe (M i).bid (A i) (u i)) := by
  have ht := (hm.bidAt.atValue hu).bidFields.proj2.proj2
  refine (ht.keep (fun i a => ∀ j ∈ A i,j ≠ u i → ¬((M i).bid j).seen a) ?_).change
    (fun i => by ext;simp only [Bid.safe,mem_filter])
  intro J j y r _ hs _
  apply (ha.via r).forAll
  intro K k w q a hv _
  have he := r.comp q
  exact (hv.ne (hu.via he)).imp
    ((hg.via he).sees (hs.via q) (hm.bidAt he a hv)).neg

omit [(i : I) → DecidableEq (V i)] in
theorem secure (hm : Ready m x M) (ha : Ready m x A) :
    Ready m x (fun i => Bid.secure (M i).bid (A i)) := by
  have hb := ha.biUnion (fun i u => ((M i).bid u).buy)
    (fun r _ h _ => (hm.bidAt r _ h).bidFields.proj1)
  have hc := ha.biUnion (fun i u => ((M i).bid u).masks)
    (fun r _ h _ => (hm.bidAt r _ h).bidFields.proj2.proj1)
  have hs := ha.biUnion (fun i => Bid.safe (M i).bid (A i))
    (fun r _ h _ => (hg.via r).safe (hm.via r) (ha.via r) h)
  exact hb.bid hc hs

theorem invoice (hp : Ready m x P) (hf : CanCall m x front) (ht : Ready m x t) :
    Ready m x (fun i => R85.Matrix.receipts (g i) (front i) (order (E i)) (P i) (t i)) :=
  let hm := hf.atValue hp
  hg.secure hm (hm.chosen ((hg.ordinaryData hp).rounded hm) ht)

theorem bookedSet (hp : Ready m x P) (hf : CanCall m x front) (ht : Ready m x t) :
    Ready m x (fun i => R85.Matrix.booked (g i) (front i) (order (E i)) (P i) (t i)) :=
  hp.union (hg.invoice hp hf ht).bidFields.proj1

theorem repayment (hp : Ready m x P) (hf : CanCall m x front) (ht : Ready m x t) :
    Ready m x (fun i => R85.Matrix.rebate (g i) (front i) (order (E i)) (P i) (t i)) :=
  let hs := (hg.invoice hp hf ht).bidFields.proj2.proj2.inter (hg.ordinaryData hp).labels
  hs.weighted (fun ⦃_ _ _⦄ _ _ h => h.rebate _) (CanCall.fixed _ _ _ (1:ℚ))

omit [(i : I) → DecidableEq (D i)] in
theorem earnings (hp : Ready m x P) (hf : CanCall m x front) :
    Ready m x (fun i => R85.Matrix.earnings (g i) (front i) (order (E i)) (P i)) :=
  (hg.ordinaryData hp).labels.weighted (fun ⦃_ _ _⦄ _ _ h => h.rebate _)
    (fun ⦃_ _ _⦄ r _ hs => ((hf.atValue hp).via r).share hs)

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem received (hp : Ready m x P) (hf : CanCall m x front) :
    Ready m x (fun i => R85.Matrix.received (g i) (front i) (P i)) := by
  have hm := hf.atValue hp
  apply (Ready.fixed m x R85.p).mul
  apply hm.papers.ids.setSum
  intro J j y r a ha _
  exact (hm.massAt r a ha).mul ((hg.via r).bill (hm.bidAt r a ha).bidFields.proj1)
end Given
end Tempo
