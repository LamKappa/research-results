import RP.Tempo.Buffer
import RP.SF85.Direct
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

open R85.Parcel R85.Net R85.Parcel.Bucket R85.Parcel.Dispatch
variable {C : Dial} {U Y : ∀ i,Prices (D i)} {Z : ∀ i,Finset (V i × V i)}
    {R : ∀ i,Finset (D i)} {M L B : ∀ i,Finset (Mask (D i))} {i₀ : ∀ i,Mask (D i)}
    {f : ∀ i,Mask (D i) → Pouch (D i)} {q₀ : ∀ i,Probe (D i)}
    {z : ∀ i,Stock (E i) (D i)} {u : ∀ i,ListOf (D i)}
    {b₀ b₁ : ∀ i,Bid (E i) (D i)} {c : I → ℚ}

namespace Public
variable (hh : Public m x g P h)
include hh
omit [(i : I) → DecidableEq (D i)] in
theorem prizes (hs : CanCall m x U) (hc : Ready m x c) :
    CanCall m x (fun i => Parcel.prizes (g i) (P i) (h i) (U i) (c i)) :=
  fun ⦃_ _ _⦄ r a ha => (Ready.fixed _ _ (0:ℚ)).ratMax
    (((hs r a ha).mul ((hh.via r).exposure ha)).subRat (hc.via r))

omit [(i : I) → DecidableEq (D i)] in
theorem accept (hs : CanCall m x U) (hc : Ready m x c) (hb : Ready m x b₀) :
    Ready m x (fun i => acceptedSale (g i) (P i) (h i) (U i) (c i) (b₀ i)) := by
  have hl : Ready m x (fun i => billed (g i) (P i) (h i) (U i) (c i) (b₀ i)) :=
    hb.bidFields.proj2.proj2.keep _ fun r a ha _ =>
      (hc.via r).ratLt ((hs r a ha).mul ((hh.via r).exposure ha))
  exact (hb.bidFields.proj1.bid hb.bidFields.proj2.proj1 hl).zip
    (hl.zip (hh.graph.bill hb.bidFields.proj1))

theorem winners (M : Setup) (hd : Ready m x d) (hs : CanCall m x U) (hc : Ready m x c)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => Parcel.winners (g i) (P i) (h i) M (d i) (U i) (c i)) :=
  (hh.search M hd (hh.prizes hs hc) hp).mapOpt _ fun r _ hv _ =>
    (hh.via r).accept (hs.via r) (hc.via r) hv

omit [(i : I) → DecidableEq (D i)] in
theorem tolerance (ha : ∀ i,((g i).labels (P i) (h i)).Nonempty) :
    Ready m x (fun i => ((g i).counter (P i) (h i) (ha i)).tol) :=
  ((Ready.fixed _ _ Rates.ε).mul (hh.labels.setSum _ fun r _ he _ =>
    (hh.via r).exposure he)).div hh.labels.card.coe

set_option maxRecDepth 4096 in
theorem store (M : Setup) (hd : Ready m x d) (hc : Ready m x c)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (ha : ∀ i,((g i).labels (P i) (h i)).Nonempty) :
    AuctionTime m x (fun i => (g i).counter (P i) (h i) (ha i))
      (fun i => Parcel.output (g i) (P i) (h i) M (d i) (c i)) :=
  by
    refine ⟨hh.labels,?_,?_,?_⟩
    · intro J j y r a ha
      exact Ready.fixed _ _ false
    · intro J j y r s hs
      dsimp only [Parcel.output]
      exact (hh.via r).winners M (hd.via r) hs (hc.via r) fun _ => hp _
    intro J j y r s hs
    dsimp only [Parcel.output]
    exact (hh.via r).direction hs (hd.via r)

theorem shop (M : Setup) (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (ha : ∀ i,((g i).labels (P i) (h i)).Nonempty) :
    AuctionTime m x (fun i => (g i).counter (P i) (h i) (ha i))
      (fun i => M.propose (hp i) (ha i)) := by
  let _ : ∀ i,Nonempty (D i) := fun i => resident (hp i) (ha i)
  exact hh.store M (namesAvailable hh.graph) (hh.tolerance ha) hp ha

theorem purchases (M : Setup) (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (ha : ∀ i,((g i).labels (P i) (h i)).Nonempty) :
    Ready m x (fun i => (g i).purchases (P i) (h i) (ha i) (M.propose (hp i) (ha i))) :=
  (hh.shop M hp ha).run
end Public
end Tempo
