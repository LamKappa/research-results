import RP.SF167.TimeTrim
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

open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}

open R67.Net.Band R67.Net.Collection
variable {u v : ∀ i,V i} {ptr : ∀ i,V i × V i}
    {cl : ∀ i,Desk.Claim (V i) (E i)} {cl' : ∀ i,Desk.Claim (V i) (E i)}
    {f : ∀ i,Desk.Sheet (V i) (E i)}
    {bs : ∀ i,List (Finset (V i) × Finset (V i))}
    {desk : ∀ i,Desk.Printed (V i) (E i)}
    {l : ∀ i,List (V i × V i)} {tr : ∀ i,V i → V i → Desk.Note (V i) ℚ}


namespace Given
variable (hg : Given m x g)
include hg

omit [(i : I) → DecidableEq (D i)] in
theorem joins (hf : Ready m x F) (hs : Ready m x S) :
    Judge m x (fun i => (g i).joins (F i) (S i)) :=
  hs.forAll _ fun r _ ha _ => (hs.via r).forAll _ fun w _ hb _ =>
    (hg.via (r.comp w)).walk (hf.via (r.comp w)) (ha.via w) hb

omit [(i : I) → DecidableEq (D i)] in
theorem gain (hn : Ready m x N) (hp : Ready m x p) (hf : Ready m x F) (hs : Ready m x S) :
    Judge m x (fun i => (g i).Gain (N i) (p i) (F i) (S i)) := by
  have hu := hp.function hg.points
  have ht := hs.forAll (fun i a => 0<p i a)
    (fun r a ha _ => (Ready.fixed _ _ 0).ratLt (hu r a ha))
  have he := ((hg.bill hf).add (hs.highest hu)).ratLt
    (hs.setSum p fun r a ha _ => hu r a ha)
  exact (hf.sub hn).and ((hg.joins hf hs).and (ht.and he))

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem unpaid (ha : Ready m x a) (hp : Ready m x p) :
    Ready m x (fun i => Collection.unpaid (a i) (p i)) := by
  apply hg.points.square hg.points
  intro J j y r _ _ hv hr
  exact (hr.eq (ha.via r)).ite (Ready.fixed ..)
    ((hg.points.via r).readTable (hp.via r) hv)

omit [(i : I) → DecidableEq (D i)] in
theorem prizeTree (hf : Ready m x F) (ha : Ready m x a) (hp : Ready m x p) :
    Ready m x (fun i => Collection.tree (g i) (F i) (a i) (p i)) := by
  have h₀ := hg.built hf.serial ha.unit hp
  have hz := (h₀.solve (hg.unpaid ha hp) (hg.schedule hf.serial)).function hg.points
  apply Ready.toSet
  apply hf.serial.filter
  intro J j y r _ hi _
  have hu := hg.ends r _ hi
  exact (hz r _ hu.proj1).eq (hz r _ hu.proj2)

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem capped (ha : Ready m x a) (hp : Ready m x p) :
    Ready m x (fun i => Collection.cap (p i) (a i)) := by
  have hv := hp.function hg.points
  apply hg.points.table
  intro J j y r b hb
  have ht := hv r b hb
  exact (ht.ratLe ((hv.atValue ha).via r)).ite ht (Ready.fixed ..)

omit [(i : I) → DecidableEq (D i)] in
theorem offered (hf : Ready m x F) (hp : Ready m x p) (ha : Ready m x a) :
    Ready m x (fun i => Collection.offered (g i) (F i) (p i) (a i)) :=
  let u := hg.capped ha hp
  let t := hg.prizeTree hf ha u
  t.zip ((hg.block t ha).live (u.function hg.points))

omit [(i : I) → DecidableEq (D i)] in
theorem gains (hf : Ready m x F) (hp : Ready m x p) :
    Ready m x (fun i => Collection.gains (g i) (F i) (p i)) := by
  apply Ready.keep
  · exact hg.points.mapSet _ (fun r _ ha => (hg.via r).offered (hf.via r) (hp.via r) ha)
  exact fun r _ h _ => (hg.via r).gain (hf.via r) (hp.via r) h.proj1 h.proj2

omit [(i : I) → DecidableEq (D i)] in
theorem pinTree (hf : Ready m x F) (hp : Ready m x p) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Collection.through (g i) (F i) (p i) (a i) (b i)) := by
  have ht := (Ready.fixed m x (1:ℚ)).add (hg.bill hf)
  apply hg.prizeTree hf ha
  apply hg.points.table
  intro J j y r _ hv
  exact ((hg.points.via r).readTable (hp.via r) hv).add
    ((hv.eq (hb.via r)).ite (ht.via r) (Ready.fixed ..))

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem prize (hs : Ready m x S) (hp : Ready m x p) :
    Ready m x (fun i => Collection.prize (S i) (p i)) :=
  hg.points.table fun ⦃_ _ _⦄ r _ hv => (hv.setMem (hs.via r)).ite
    ((Ready.fixed _ _ (1-Δ)).mul ((hg.points.via r).readTable (hp.via r) hv))
    (Ready.fixed ..)

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem credit (hs : Ready m x S) (hp : Ready m x p) (ht : Ready m x t) :
    Ready m x (fun i => Band.net (p i) (S i) (t i)) :=
  ht.subRat ((Ready.fixed _ _ (1-Δ)).mul
    (hs.setSum _ fun r _ hv _ => (hg.points.via r).readTable (hp.via r) hv))
end Given
end Tempo
