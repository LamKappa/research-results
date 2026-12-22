import RP.SF167.TimeTasks
namespace Tempo
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R67.Parcel R67.Net R67.Parcel.Bucket R67.Parcel.Dispatch
variable {C : Dial} {U Y : ∀ i,Prices (D i)} {Z : ∀ i,Finset (V i × V i)}
    {R : ∀ i,Finset (D i)} {M L B : ∀ i,Finset (Mask (D i))} {i₀ : ∀ i,Mask (D i)}
    {f : ∀ i,Mask (D i) → Pouch (D i)} {q₀ : ∀ i,Probe (D i)}
    {z : ∀ i,Stock (E i) (D i)} {u : ∀ i,ListOf (D i)}
    {b₀ b₁ : ∀ i,Bid (E i) (D i)} {c : I → ℚ}


instance offerCode {D : Type} [QCode D] [Fintype D] : QCode (Probe D) where
  word a := word (a.root,a.base,a.pool)
  sep := by
    intro x y he
    have hh := QCode.sep he
    cases x;cases y;simp_all

instance stockCode {E D : Type} [QCode E] [QCode D] [Fintype D] : QCode (Stock E D) where
  word a := word (a.buys,a.paid,a.main)
  sep := by
    intro x y he
    have hh := QCode.sep he
    cases x;cases y;simp_all

instance bidCode {E D : Type} [QCode E] [QCode D] [Fintype D] : QCode (Bid E D) where
  word a := word (a.buy,a.masks,a.claim)
  sep := by
    intro x y he
    have hh := QCode.sep he
    cases x;cases y;simp_all

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.bidFields (hb : Ready m x b₀) :
    Ready m x (fun i => ((b₀ i).buy,(b₀ i).masks,(b₀ i).claim)) := hb
omit [(i : I) → DecidableEq (D i)] in
theorem Ready.probeFields (hq : Ready m x q₀) :
    Ready m x (fun i => ((q₀ i).root,(q₀ i).base,(q₀ i).pool)) := hq
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.stockFields (hz : Ready m x z) :
    Ready m x (fun i => ((z i).buys,(z i).paid,(z i).main)) := hz

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.bid (hp : Ready m x P) (hm : Ready m x M) (hl : Ready m x L) :
    Ready m x (fun i => (⟨P i,M i,L i⟩ : Bid (E i) (D i))) :=
  hp.zip (hm.zip hl)
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.newStock {o : I → Bool} (hp : Ready m x P) (hm : Ready m x M)
    (ho : Ready m x o) :
    Ready m x (fun i => (⟨P i,M i,o i⟩ : Stock (E i) (D i))) :=
  hp.zip (hm.zip ho)
omit [(i : I) → DecidableEq (D i)] in
theorem Ready.newProbe (hr : Ready m x R) (hm : Ready m x M) (hl : Ready m x L) :
    Ready m x (fun i => (⟨R i,M i,L i⟩ : Probe (D i))) :=
  hr.zip (hm.zip hl)

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem Given.unitName (hg : Given m x g) (hd : Ready m x d) :
    Ready m x (fun i => Port.unitName (d i)) :=
  hg.names.table fun ⦃_ _ _⦄ r _ ha =>
    (ha.eq (hd.via r)).ite (Ready.fixed ..) (Ready.fixed ..)

theorem Ready.collected (hm : Ready m x M) (hf : CanCall m x f) :
    Ready m x (fun i => Pouch.collected (f i) (M i)) :=
  hm.biUnion _ fun r a ha _ => (hf r a ha).contents

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem Given.useNames (hg : Given m x g) (hp : Ready m x P)
    (hr : Ready m x R) (hm : Ready m x M) :
    Ready m x (fun i => Port.onNames (P i) (R i) (M i)) :=
  hp.bid (hr.mapSet _ (fun r _ hd => (hg.via r).unitName hd)) hm

omit [(i : I) → DecidableEq (V i)] in
theorem Given.column (hg : Given m x g) (hp : Ready m x P)
    (hf : CanCall m x f) (hq : Ready m x q₀) (hz : Ready m x z) :
    Ready m x (fun i => columnOf (P i) (f i) (q₀ i) (z i)) := by
  have ht := hz.stockFields
  have he := ht.proj2.proj2.flag
  exact hg.useNames (ht.proj1.diff hp)
    ((he.ite hq.probeFields.proj1 (Ready.vac ..)).union (ht.proj2.proj1.collected hf))
    ((he.ite hq.probeFields.proj2.proj1 (Ready.vac ..)).union ht.proj2.proj1)
end Tempo
