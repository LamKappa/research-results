import RP.Tempo.SyncGraph

/-! Gains -/
namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R85.Net R85.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R85.Net.Band R85.Net.Collection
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
end Tempo.Joint

/-! Papers -/

namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R85.Net R85.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R85.Net.Band R85.Net.Collection
variable {u v : ∀ i,V i} {ptr : ∀ i,V i × V i}
    {cl : ∀ i,Desk.Claim (V i) (E i)} {cl' : ∀ i,Desk.Claim (V i) (E i)}
    {f : ∀ i,Desk.Sheet (V i) (E i)}
    {bs : ∀ i,List (Finset (V i) × Finset (V i))}
    {desk : ∀ i,Desk.Printed (V i) (E i)}
    {l : ∀ i,List (V i × V i)} {tr : ∀ i,V i → V i → Desk.Note (V i) ℚ}
omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] in
theorem Ready.paper (hf : Ready m x F) (hs : Ready m x S) :
    Ready m x (fun i => (⟨F i,S i⟩ : Desk.Claim (V i) (E i))) := hf.zip hs
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] in
theorem Ready.terms (hc : Ready m x cl) : Ready m x (fun i => ((cl i).items,(cl i).names)) := hc

theorem Ready.noPaper (m : I → Scale) (x : I → Word)
    (V E : I → Type) [∀ i,QCode (V i)] [∀ i,QCode (E i)] :
    Ready m x (fun i => Desk.nil (V i) (E i)) :=
  (Ready.vac m x E).paper (Ready.vac m x V)
omit [(i : I) → DecidableEq (E i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] in
theorem Ready.extraPaper (hc : Ready m x cl) (hs : Ready m x S) :
    Ready m x (fun i => Desk.accept (cl i) (S i)) :=
  hc.terms.proj1.paper (hc.terms.proj2.union hs)
namespace Given
variable (hg : Given m x g)
include hg
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem anyPaper : Capped m x (fun i (_ : Desk.Claim (V i) (E i)) => True) :=
  ((Capped.field hg.edges).pair (Capped.field hg.points)).ofCode
    (f:=fun _ v => (v.items,v.names)) (fun _ _ => rfl) (fun _ _ _ => ⟨trivial,trivial⟩)
omit [(i : I) → DecidableEq (D i)] in
theorem trimmed (hc : Ready m x cl) :
    Ready m x (fun i => Desk.shrink (g i) (cl i)) :=
  (hg.keep hc.terms.proj1.serial).toSet.paper hc.terms.proj2
omit [(i : I) → DecidableEq (D i)] in
omit [(i : I) → DecidableEq (E i)] in
theorem paperPrice (hp : Ready m x p) (hc : Ready m x cl) :
    Ready m x (fun i => Desk.debit (g i) (p i) (cl i)) :=
  hg.credit hc.terms.proj2 hp (hg.bill hc.terms.proj1)
omit [(i : I) → DecidableEq (D i)] in
theorem part (hp : Ready m x p) (ha : Ready m x A) (hv : Ready m x v)
    (hc : Ready m x cl) (hu : Ready m x u) :
    Ready m x (fun i => Desk.part (g i) (p i) (A i) (v i) (cl i) (u i)) :=
  let hs := hc.terms.proj2.diff ha
  let ht := hg.pinTree hc.terms.proj1 (hg.prize hs hp) hv hu
  ht.paper ((hg.block ht hv).inter hs)
omit [(i : I) → DecidableEq (D i)] in
theorem side (hp : Ready m x p) (ha : Ready m x A)
    (hu : Ready m x u) (hv : Ready m x v) (hc : Ready m x cl) :
    Ready m x (fun i => Desk.side (g i) (p i) (A i) (u i) (v i) (cl i)) := by
  have hs : Ready m x (fun i => Desk.candidates (g i) (A i) (v i) (cl i)) :=
    ha.keep _ fun r _ h _ => (hg.via r).walk (hc.terms.proj1.via r) h (hv.via r)
  apply hg.part hp ha hv hc
  apply hs.serial.cheapest _ hu
  intro J j y r _ hz
  have h := hg.via r
  exact h.paperPrice (hp.via r) (h.part (hp.via r) (ha.via r) (hv.via r) (hc.via r) hz)
omit [(i : I) → DecidableEq (D i)] in
theorem addPaper (hp : Ready m x p) (ha : Ready m x A) (hc : Ready m x cl)
    (hu : Ready m x u) (hv : Ready m x v) (hr : Ready m x cl') :
    Ready m x (fun i => Desk.attach (g i) (p i) (A i) (cl i) (u i) (v i) (cl' i)) :=
  let e := (hg.side hp (ha.union hc.terms.proj2) hu hv hr).terms
  (hc.terms.proj1.union e.proj1).paper (hc.terms.proj2.union e.proj2)
end Given
end Tempo.Joint

/-! Staple -/
namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R85.Net R85.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R85.Net.Band R85.Net.Collection
variable {u v : ∀ i,V i} {ptr : ∀ i,V i × V i}
    {cl : ∀ i,Desk.Claim (V i) (E i)} {cl' : ∀ i,Desk.Claim (V i) (E i)}
    {f : ∀ i,Desk.Sheet (V i) (E i)}
    {bs : ∀ i,List (Finset (V i) × Finset (V i))}
    {desk : ∀ i,Desk.Printed (V i) (E i)}
    {l : ∀ i,List (V i × V i)} {tr : ∀ i,V i → V i → Desk.Note (V i) ℚ}
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → Fintype (E i)] in
theorem Ready.printFields (hd : Ready m x desk) :
    Ready m x (fun i => ((desk i).toll,(desk i).file,(desk i).quotes)) := hd
namespace Given
variable (hg : Given m x g)
include hg
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem anyFile :
    Capped m x (fun i (_ : Desk.Sheet (V i) (E i)) => True) :=
  (Capped.table hg.points (Capped.table hg.points hg.anyPaper)).shrink
    fun _ _ _ _ _ => trivial
omit [(i : I) → DecidableEq (D i)] in
theorem weave (hp : Ready m x p) (hf : Ready m x f) (hs : Ready m x S)
    (hc : Ready m x cl) (hl : Ready m x l) :
    Ready m x (fun i => Desk.weave (g i) (p i) (f i) (S i) (cl i) (l i)) := by
  have he := ((Capped.field hg.points).pair hg.anyPaper).tame
    (v:=fun i => (S i,cl i)) (l:=fun i => (l i).reverse)
    (f:=fun i => Flight.glue (g i) (p i) (f i)) (fun _ _ _ => ⟨trivial,trivial⟩)
  refine (hl.reverse.induct (hs.zip hc) he ?_).proj2.change fun i => Flight.glued ..
  intro J j y r v z hv hz _
  have h := hg.via r
  have ht := (hf.via r).cell h.points h.points hv.proj1 hv.proj2
  exact (hv.proj2.insert hz.proj1).zip
    (h.addPaper (hp.via r) hz.proj1 hz.proj2 hv.proj1 hv.proj2 ht)
omit [(i : I) → DecidableEq (D i)] in
theorem pricedItems (hn : Ready m x N) (hp : Ready m x p) (hf : Ready m x f) :
    Ready m x (fun i => Desk.bids (g i) (N i) (p i) (f i)) := by
  have hw : Ready m x (fun i => Desk.rows (g i) (N i)) :=
    (hg.points.universeProd hg.points).keep _
      fun r _ h _ => (hg.via r).walk (hn.via r) h.proj1 h.proj2
  apply hw.biUnion
  intro J j y r v hv _
  have h := hg.via r
  have ht := (hf.via r).cell h.points h.points hv.proj1 hv.proj2
  exact h.gains (h.trimmed ht).terms.proj1 (hp.via r)
omit [(i : I) → DecidableEq (D i)] in
theorem checkDesk (hn : Ready m x N) (hp : Ready m x p) (hq : Ready m x q) (hf : Ready m x f) :
    Ready m x (fun i => Desk.check (g i) (N i) (p i) (q i) (f i)) := by
  have hu : Ready m x (fun i => Desk.save (g i) (f i)) :=
    hg.points.square hg.points _ fun r _ _ ha hb =>
      (hg.via r).trimmed ((hf.via r).cell (hg.points.via r) (hg.points.via r) ha hb)
  have ht := hg.pricedItems hn hp hf
  change Ready m x (fun i => ((Desk.check (g i) (N i) (p i) (q i) (f i)).toll,
    (Desk.check (g i) (N i) (p i) (q i) (f i)).file,
    (Desk.check (g i) (N i) (p i) (q i) (f i)).quotes))
  exact (hq.zip (hu.zip ht)).change fun i => by
    dsimp only [Desk.check]
    rw [Desk.fetch_buffer (by simp),Desk.fetch_buffer (by simp)]
omit [(i : I) → DecidableEq (D i)] in
theorem originals (hn : Ready m x N) (ht : Ready m x tr) :
    Ready m x (fun i => Desk.originals (g i) (N i) (tr i)) := by
  let f := fun i a b => (⟨Desk.rawList (g i) (N i) ((tr i) a b).trace,∅⟩:
    Desk.Claim (V i) (E i))
  have he : Ready m x f :=
    hg.points.square hg.points _ fun r _ _ ha hb =>
      ((hg.via r).pathList (hn.via r)
        ((ht.via r).cell (hg.points.via r) (hg.points.via r) ha hb).traces).paper (Ready.vac ..)
  exact he.change fun i => by rw [Desk.originals,Desk.square_eq (by simp)]
omit [(i : I) → DecidableEq (D i)] in
theorem initialDesk (hn : Ready m x N) (hp : Ready m x p) :
    Ready m x (fun i => Desk.initial (g i) (N i) (p i)) := by
  have ht := hg.routes hn (hg.base hn)
  have hr : Ready m x (fun i => routeCost (g i) (N i) (baseCost (g i) (N i))) :=
    hg.points.square hg.points _ fun r _ _ ha hb =>
      ((ht.via r).cell (hg.points.via r) (hg.points.via r) ha hb).fees
  exact hg.checkDesk hn hp hr (hg.originals hn ht)
end Given
end Tempo.Joint

/-! Draft -/
namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R85.Net R85.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R85.Net.Band R85.Net.Collection
variable {u v : ∀ i,V i} {ptr : ∀ i,V i × V i}
    {cl : ∀ i,Desk.Claim (V i) (E i)} {cl' : ∀ i,Desk.Claim (V i) (E i)}
    {f : ∀ i,Desk.Sheet (V i) (E i)}
    {bs : ∀ i,List (Finset (V i) × Finset (V i))}
    {desk : ∀ i,Desk.Printed (V i) (E i)}
    {l : ∀ i,List (V i × V i)} {tr : ∀ i,V i → V i → Desk.Note (V i) ℚ}
namespace Given
variable (hg : Given m x g) (hn : Ready m x N) (hp : Ready m x p)
    (hs : Ready m x S) (hh : Ready m x H) (hq : Ready m x q)
include hg hp hs hq
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem arcAt :
    Ready m x (fun i => Desk.arcAt (q i) (p i) (S i)) := by
  have hm := (Ready.fixed m x (200000:ℚ)).mul (hs.highest (hp.function hg.points))
  exact hg.points.square hg.points _ fun r _ _ ha hb =>
    ((hq.via r).cell (hg.points.via r) (hg.points.via r) ha hb).add (hm.via r)
include hn hh

theorem offerPrices (n : ℕ) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => planPrices (g i) (N i) (Desk.arcAt (q i) (p i) (S i)) (p i)
      (H i) (a i) (b i) n) := by
  have hτ := hg.plans hn (hg.arcAt hp hs hq) ha.singleton n
  have ht := hτ.keep (fun i z => b i ∈ z.1) (fun r _ hv _ => (hb.via r).setMem hv.proj1)
  exact ht.image _ (fun r _ hz _ =>
    (hg.via r).credit (hz.proj1.inter (hh.via r)) (hp.via r) hz.proj2)

theorem draftPrices (n : ℕ) :
    Ready m x (fun i => Desk.draftPrices (g i) (N i) (p i) (S i) (H i) (q i) n) := by
  apply hg.points.square hg.points
  intro J j y r a b ha hb
  have h := hg.via r
  have ht := h.offerPrices (hn.via r) (hp.via r) (hs.via r) (hh.via r) (hq.via r) n ha hb
  exact (((hq.via r).cell h.points h.points ha hb).insert ht).minimum fun _ => insert_nonempty ..

theorem fitting (n : ℕ) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Desk.fittingPlans (g i) (N i) (p i) (S i) (H i) (q i)
      n (a i) (b i)) := by
  have hu := hg.scripts hn (hg.arcAt hp hs hq) ha.singleton n
  have hv := (hg.draftPrices hn hp hs hh hq n).cell hg.points hg.points ha hb
  exact hu.keep _ fun r _ ht _ =>
    ((hb.via r).setMem ht.proj1.proj1).and
      (((hg.via r).credit (ht.proj1.proj1.inter (hh.via r)) (hp.via r)
        ht.proj1.proj2).eq (hv.via r))
set_option maxHeartbeats 800000 in
theorem draft (hf : Ready m x f) (n : ℕ) :
    Ready m x (fun i => Desk.draft (g i) (N i) (p i) (S i) (H i) (q i) (f i) n) := by
  let R := fun i a b => match (Desk.fittingPlans (g i) (N i) (p i) (S i)
    (H i) (q i) n a b).serial.head? with
    | none => f i a b
    | some z =>
      Desk.accept (Desk.weave (g i) (p i) (f i) {a} (Desk.nil _ _) z.2) (z.1.1 ∩ H i)
  have he : Ready m x R := by
    apply hg.points.square hg.points
    intro J j y r a b ha hb
    have h := hg.via r
    have hz := h.fitting (hn.via r) (hp.via r) (hs.via r) (hh.via r) (hq.via r) n ha hb
    apply hz.serial.headOpt.byOption
    · exact fun u ht => (((hf.via r).cell h.points h.points ha hb).via u).change
        fun i => by dsimp only [R];rw [ht]
    intro K k t u z hv ht
    have h' := hg.via (r.comp u)
    have hu := h'.weave (hp.via (r.comp u)) (hf.via (r.comp u)) (ha.singleton.via u)
      (Ready.noPaper ..) hv.proj2
    exact (hu.extraPaper (hv.proj1.proj1.inter (hh.via (r.comp u)))).change
      fun i => by dsimp only [R];rw [ht]
  apply he.change
  intro i
  rw [Desk.draft,Desk.square_eq (by simp)]
  funext a b
  dsimp only [R]
  cases (Desk.fittingPlans (g i) (N i) (p i) (S i) (H i) (q i) n a b).serial.head? <;> rfl
omit hq in
theorem brief (hd : Ready m x desk) (k : ℕ) :
    Ready m x (fun i => Desk.brief (g i) (N i) (p i) (S i) (H i) k (desk i)) :=
  hg.checkDesk hn hp (hg.draftPrices hn hp hs hh hd.printFields.proj1 (2*(3*k)+1))
    (hg.draft hn hp hs hh hd.printFields.proj1 hd.printFields.proj2.proj1 (2*(3*k)+1))
end Given
end Tempo.Joint

/-! Extend -/
namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R85.Net R85.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R85.Net.Band R85.Net.Collection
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
theorem recover (hp : Ready m x p) (hq : Ready m x q) (hf : Ready m x f)
    (ht : Ready m x tr) :
    Ready m x (fun i => Desk.recover (g i) (p i) (q i) (f i) (tr i)) := by
  let U := fun i a b => if q i a b ≤ (tr i a b).fee then f i a b
    else Desk.weave (g i) (p i) (f i) {a} (Desk.nil _ _) (tr i a b).trace
  have hu : Ready m x U := by
    apply hg.points.square hg.points
    intro J j y r a b ha hb
    have h := hg.via r
    have hv := h.points
    have hx := (ht.via r).cell hv hv ha hb
    have he := ((hq.via r).cell hv hv ha hb).ratLe hx.fees
    exact he.ite ((hf.via r).cell hv hv ha hb)
      (h.weave (hp.via r) (hf.via r) ha.singleton (Ready.noPaper ..) hx.traces)
  exact hu.change fun _ => by rw [Desk.recover,Desk.square_eq (by simp)]
omit [(i : I) → DecidableEq (D i)] in
theorem extend (hn : Ready m x N) (hp : Ready m x p) (hs : Ready m x S)
    (hd : Ready m x desk) :
    Ready m x (fun i => Desk.extend (g i) (N i) (p i) (S i) (desk i)) := by
  have hq := hd.printFields.proj1
  have ht := hg.routes hn (hg.arcAt hp hs hq)
  apply hg.checkDesk hn hp _ (hg.recover hp hq hd.printFields.proj2.proj1 ht)
  apply hg.points.square hg.points
  intro J j y r a b ha hb
  have h := hg.points.via r
  exact ((hq.via r).cell h h ha hb).ratMin ((ht.via r).cell h h ha hb).fees

theorem push (hn : Ready m x N) (hp : Ready m x p) (hs : Ready m x S)
    (hh : Ready m x H) (k : ℕ) (hd : Ready m x desk) :
    Ready m x (fun i => Desk.push (g i) (N i) (p i) (S i) (H i) k (desk i)) := by
  have he := hg.brief hn hp hs hh hd k
  exact (hd.printFields.proj2.proj2.eq (Ready.vac ..)).ite
    ((he.printFields.proj2.proj2.eq (Ready.vac ..)).ite (hg.extend hn hp (hs.union hh) he) he) hd
end Given
end Tempo.Joint

/-! Stairs -/
namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R85.Net R85.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R85.Net.Band R85.Net.Collection
variable {u v : ∀ i,V i} {ptr : ∀ i,V i × V i}
    {cl : ∀ i,Desk.Claim (V i) (E i)} {cl' : ∀ i,Desk.Claim (V i) (E i)}
    {f : ∀ i,Desk.Sheet (V i) (E i)}
    {bs : ∀ i,List (Finset (V i) × Finset (V i))}
    {desk : ∀ i,Desk.Printed (V i) (E i)}
    {l : ∀ i,List (V i × V i)} {tr : ∀ i,V i → V i → Desk.Note (V i) ℚ}
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {M : ∀ i,Finset (T i)} {Y : ∀ i,T i → ℚ} {i₀ : ∀ i,T i}

theorem Ready.downstairs [∀ i,Fintype (T i)] (hm : Ready m x M) (hy : CanCall m x Y) :
    Ready m x (fun i => Desk.below (Y i) (M i)) := by
  have ha := hm.mapSet (fun i => Desk.lower (Y i) (M i)) (fun u a ha =>
    (hm.via u).keep _ (fun s _ hb _ => (hy (u.comp s) _ hb).ratLe ((hy u _ ha).via s)))
  have hz : Ready m x (fun i => Desk.cuts (Y i) (M i)) := by
    apply ha.keep
    intro J j y u K hk _
    have hs := hm.via u
    apply (hk.strict hs).and
    apply hk.forAll
    intro H h x' v a hp _
    apply ((hs.diff hk).via v).forAll
    intro X x z w b hr _
    exact ((Ready.fixed _ z (Band.gap)).mul
      (hy ((u.comp v).comp w) _ (hp.via w))).ratLe (hy ((u.comp v).comp w) _ hr)
  exact hz.biUnion (fun _ => id) (fun _ _ h _ => h)
open Flight
omit [(i : I) → DecidableEq (T i)] in
theorem Ready.floorBand (hm : Ready m x M) (hy : CanCall m x Y) :
    Ready m x (fun i => Flight.lowBand (Y i) (M i)) := by
  have hh := (hm.mapSet Y (fun u a h => hy u a h)).serial
  have hv := (hh.least (f:=fun _ => id) fun ⦃_ _ _⦄ _ _ h => h).fromOption (Ready.fixed _ _ 0)
  exact hm.keep _ fun u _ ha _ =>
    (hy u _ ha).ratLe ((Ready.fixed _ _ (Band.gap)).mul (hv.via u))

theorem Ready.labelUp (hm : Ready m x M) (hy : CanCall m x Y)
    (hi : Ready m x i₀) :
    Ready m x (fun i => Desk.labels (Y i) (M i).card (M i) (i₀ i)) := by
  have ht := hm.subsets.trail (f:=fun i => deeper (Y i)) hm.serial hm
    (fun _ => Subset.rfl) (fun _ _ h => Subset.trans sdiff_subset h)
    (fun r _ hs _ => hs.diff (hs.floorBand (hy.via r)))
  have hs := (Capped.nat (m:=m) (x:=x) ht.lengthBound).tame
    (f:=fun i => score (Y i) (i₀ i)) (v:=fun _ => 0)
    (fun i t he => (score_le ..).trans he.length_le)
  refine (ht.induct (Ready.fixed m x 0) hs ?_).change ?_
  · intro J j y u S z hs hz _
    exact hs.inhabited.ite (((hi.via u).setMem (hs.floorBand (hy.via u))).ite
      (Ready.fixed ..) (hz.addNat (Ready.fixed ..))) (Ready.fixed ..)
  intro i
  rw [earns,length_serial]
end Tempo.Joint

/-! Stops -/

namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R85.Net R85.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R85.Net.Band R85.Net.Collection
variable {u v : ∀ i,V i} {ptr : ∀ i,V i × V i}
    {cl : ∀ i,Desk.Claim (V i) (E i)} {cl' : ∀ i,Desk.Claim (V i) (E i)}
    {f : ∀ i,Desk.Sheet (V i) (E i)}
    {bs : ∀ i,List (Finset (V i) × Finset (V i))}
    {desk : ∀ i,Desk.Printed (V i) (E i)}
    {l : ∀ i,List (V i × V i)} {tr : ∀ i,V i → V i → Desk.Note (V i) ℚ}

theorem Ready.pieces (hs : Ready m x S) (hp : CanCall m x p) :
    Ready m x (fun i => Flight.pieces (p i) (S i).card (S i)) := by
  have ht := hs.subsets.trail (f:=fun i => Desk.below (p i)) hs.serial hs
    (fun _ => Subset.rfl) (fun _ _ h => (Desk.lower_subset ..).trans h)
    (fun r _ ha _ => ha.downstairs (hp.via r))
  have hz := ht.filter (fun _ S => S≠∅) (fun _ _ h _ => h.ne (Ready.vac ..))
  have hu := hz.map (fun i => Flight.panel (p i)) (fun u _ ha _ =>
    (ha.downstairs (hp.via u)).zip (ha.diff (ha.downstairs (hp.via u))))
  exact hu.change fun i => by rw [length_serial];rfl
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem Given.area (hg : Given m x g) (hp : Ready m x p)
    {y : ∀ i,Desk.Test (V i)} (hy : Ready m x y) :
    Ready m x (fun i => Desk.area (p i) (y i)) := by
  have hx := hp.function hg.points
  have hw : Ready m x (fun i => Band.under (p i) (y i).1) := hg.points.keep _ fun r a ha _ =>
    let ht := hx r a ha
    ((Ready.fixed _ _ 0).ratLt ht).and (ht.ratLe ((hx.atValue hy.proj1).via r))
  apply hw.keep
  intro J j u r a ha _
  have ht := (hw.via r).labelUp (hx.via r) ha
  refine (Ready.remainder (hw.amount.list.via r) ht (hy.proj2.via r) ?_).neg
  intro i
  rw [← Flight.earns]
  exact (Flight.score_le ..).trans (trail_length ..).le
end Tempo.Joint

/-! DeskRun -/
namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R85.Net R85.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R85.Net.Band R85.Net.Collection
variable {u v : ∀ i,V i} {ptr : ∀ i,V i × V i}
    {cl : ∀ i,Desk.Claim (V i) (E i)} {cl' : ∀ i,Desk.Claim (V i) (E i)}
    {f : ∀ i,Desk.Sheet (V i) (E i)}
    {bs : ∀ i,List (Finset (V i) × Finset (V i))}
    {desk : ∀ i,Desk.Printed (V i) (E i)}
    {l : ∀ i,List (V i × V i)} {tr : ∀ i,V i → V i → Desk.Note (V i) ℚ}
open Flight

theorem Ready.totalCount {A : I → Type} [∀ i,QCode (A i)] [∀ i,Fintype (A i)]
    (h : Ready m x (fun i => (univ:Finset (A i)))) :
    Meter m x (fun i => Fintype.card (A i)) :=
  h.amount.change fun _ => card_univ
namespace Given
variable (hg : Given m x g)
include hg
omit [(i : I) → DecidableEq (D i)] in
theorem bandChart (hn : Ready m x N) (hp : Ready m x p) :
    ∃ d : I → Chart, Small (fun i => (m i).size (x i)) (fun i => (d i).bits) ∧
      ∀ i,RatesOk (d i) (m i) (p i) ∧
        ∀ a b,(d i).accepts (m i) ((Desk.initial (g i) (N i) (p i)).toll a b) := by
  have hf : Ready m x (fun i v => margin (p i v)) :=
    hg.points.table fun ⦃_ _ _⦄ u _ hv =>
      (Ready.fixed _ _ (200000:ℚ)).mul ((hg.points.via u).readTable (hp.via u) hv)
  have ht : Ready m x (fun i v => (1-Δ)*p i v) :=
    hg.points.table fun ⦃_ _ _⦄ u _ hv =>
      (Ready.fixed _ _ (1-Δ)).mul ((hg.points.via u).readTable (hp.via u) hv)
  obtain ⟨a,ha,hh⟩ := hf.rates
  obtain ⟨b,hb,hb'⟩ := ht.rates
  obtain ⟨c,hc,hc'⟩ := (hg.initialDesk hn hp).printFields.proj1.chart
  exact ⟨fun i => ((a i).combine (b i)).combine (c i),(ha.add hb).add hc,
    fun i => ⟨⟨fun v => ((hh i v).lift1 _).lift1 _,fun v => ((hb' i v).lift2 _).lift1 _⟩,
      fun x y => (hc' i x y).lift2 _⟩⟩
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem storedDesk {d : I → Chart}
    (hd : Small (fun i => (m i).size (x i)) (fun i => (d i).bits)) :
    Capped m x (fun i => Flight.Sized (E:=E i) (V:=V i) (d i) (m i)) := by
  have hv := hg.points.totalCount.small
  have he := ((Capped.field hg.edges).pair (Capped.field hg.points)).sets ((hv.mul hv).mul hv)
  have ht := Capped.table hg.points (Capped.table hg.points (Capped.chart hd))
  exact (ht.pair (hg.anyFile.pair he)).ofCode
    (f:=fun i h => (h.toll,h.file,h.quotes)) (fun _ _ => rfl)
    (fun i h e => ⟨e.1,trivial,e.2,fun _ _ => ⟨trivial,trivial⟩⟩)

theorem preset (hn : Ready m x N) (hp : Ready m x p) (k : ℕ) (hs : Ready m x S) :
    Ready m x (fun i => Desk.print (g i) (N i) (p i) k (S i).card (S i)) := by
  have ht := hs.pieces (hp.function hg.points)
  obtain ⟨d,hd,he⟩ := hg.bandChart hn hp
  have hv := hg.points.totalCount.small
  have hr : Small (fun i => (m i).size (x i)) (fun i => Flight.rent k (Fintype.card (V i))) :=
    (((Small.const _ (1+2*(2*(3*k)+1))).add hv).add (Small.const _ 1)).add hv
  let l := fun i => Flight.pieces (p i) (S i).card (S i)
  let c := fun i => (d i).grow ((l i).length*Flight.rent k (Fintype.card (V i)))
  have hc : Small (fun i => (m i).size (x i)) (fun i => (c i).bits) :=
    hd.add ((Small.const _ 2).mul (ht.lengthBound.mul hr))
  have hu := (hg.storedDesk hc).tame (l:=l)
    (v:=fun i => Desk.initial (g i) (N i) (p i))
    (f:=fun i => printStep (g i) (N i) (p i) k)
    (fun i t e => (end_size (g i) (N i) k (he i).1 (he i).2 t).relax
       (Nat.mul_le_mul_right _ e.length_le))
  refine (ht.induct (hg.initialDesk hn hp) hu ?_).change fun i => printed ..
  exact fun r _ _ hz hb _ => (hg.via r).push (hn.via r) (hp.via r) hz.proj1 hz.proj2 k hb

theorem reader (hn : Ready m x N) (k : ℕ) (hp : Ready m x p) :
    Ready m x (fun i => Desk.reader (g i) (N i) k (p i)) := by
  have hd := hg.points.universeProd (Ready.fixed m x (univ:Finset (Fin Band.shifts)))
  apply Ready.headOpt
  apply Ready.serial
  apply hd.biUnion
  intro J j y r v hv _
  have ht := hg.via r
  exact (ht.preset (hn.via r) (hp.via r) k (ht.area (hp.via r) hv)).printFields.proj2.proj2
end Given
end Tempo.Joint

/-! Play -/

namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R85.Net R85.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R85.Net.Band R85.Net.Collection
variable {u v : ∀ i,V i} {ptr : ∀ i,V i × V i}
    {cl : ∀ i,Desk.Claim (V i) (E i)} {cl' : ∀ i,Desk.Claim (V i) (E i)}
    {f : ∀ i,Desk.Sheet (V i) (E i)}
    {bs : ∀ i,List (Finset (V i) × Finset (V i))}
    {desk : ∀ i,Desk.Printed (V i) (E i)}
    {l : ∀ i,List (V i × V i)} {tr : ∀ i,V i → V i → Desk.Note (V i) ℚ}
namespace Given
variable (hg : Given m x g) (hn : Ready m x N) (hp : Ready m x p) (ht : Ready m x t)
include hg
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem allowance (ht : Ready m x t) :
    Ready m x (fun i => Net.allowance (V i) (t i)) :=
  ((Ready.fixed _ _ R85.Δ).mul ht).div hg.points.totalCount.ready.coe
include hp ht
omit [(i : I) → DecidableEq (D i)] in
theorem discounted (hf : Ready m x F) :
    Ready m x (fun i => less (Net.allowance (V i) (t i)) (Track.price (g i) (F i) (p i))) := by
  have hr := (hg.salesPrice hf hp).function hg.points
  have he := hg.allowance ht
  exact hg.points.table fun ⦃_ _ _⦄ r _ ha =>
    (Ready.fixed _ _ (0:ℚ)).ratMax ((hr r _ ha).subRat (he.via r))
include hn

theorem changeStep {k : ℕ} (h₀ : Enough Band.shifts k) (hf : Ready m x F) :
    Ready m x (fun i => Flight.step (g i) (p i) (t i)
      (Desk.scanner (g i) (N i) h₀) (F i)) := by
  have he := hg.reader hn k (hg.discounted hp ht hf)
  apply he.byOption
  · exact fun r h => (hf.via r).change fun i => by dsimp only [Flight.step,Desk.scanner];rw [h]
  intro J j y r z hz hh
  exact ((hg.via r).changeBy (hf.via r) (hp.via r) hz.proj1 hz.proj2).change
    fun i => by dsimp only [Flight.step,Desk.scanner];rw [hh]

theorem level {k : ℕ} (h₀ : Enough Band.shifts k) (hf : Ready m x F) :
    Ready m x (fun i => Track.level (g i) (p i) (t i) (Desk.scanner (g i) (N i) h₀) (F i)) := by
  have hl : Meter m x (fun i => Net.rounds (V i)) :=
    (Meter.fixed _ _ 200000).mul hg.points.totalCount
  let e := fun i => Flight.step (g i) (p i) (t i) (Desk.scanner (g i) (N i) h₀)
  have hz := (Capped.field hg.edges).cycle (f:=e) hl (hg.settleSet hf hp)
    (fun _ _ _ => trivial) fun r _ ha _ => (hg.via r).changeStep (hn.via r)
      (hp.via r) (ht.via r) h₀ ha
  exact hz.change fun i => Flight.run ..
end Given
end Tempo.Joint

/-! High -/
namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R85.Net R85.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}
open R85.Net.Band R85.Net.Collection
variable {u v : ∀ i,V i} {ptr : ∀ i,V i × V i}
    {cl : ∀ i,Desk.Claim (V i) (E i)} {cl' : ∀ i,Desk.Claim (V i) (E i)}
    {f : ∀ i,Desk.Sheet (V i) (E i)}
    {bs : ∀ i,List (Finset (V i) × Finset (V i))}
    {desk : ∀ i,Desk.Printed (V i) (E i)}
    {l : ∀ i,List (V i × V i)} {tr : ∀ i,V i → V i → Desk.Note (V i) ℚ}
open R85.Orders
namespace Public
variable (hh : Public m x g P h)
include hh

theorem stages {k : ℕ} (h₀ : Enough Band.shifts k)
    (hp : Ready m x p) (hr : ∀ i,(g i).Roster (P i) (h i) (S i) (p i)) (n : ℕ) :
    Ready m x (fun i => (Track.itinerary (g i) (hr i)
      (fun r => Desk.scanner ((g i).scaled (hr i) r) ((g i).menu (P i) (h i) (p i)) h₀)
      n).items) := by
  have ht := hh.trials hp
  induction n with
  | zero =>
    refine ((hh.scaled hr 0).level ht hp hh.volume h₀ (Ready.vac ..)).change ?_
    intro i;rw [Track.itinerary];rfl
  | succ n ih =>
    refine ((hh.scaled hr (n+1)).level ht hp hh.volume h₀ ih).change ?_
    intro i;rw [Track.itinerary];rfl

theorem high {k : ℕ} (h₀ : Enough Band.shifts k)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => (Track.high (g i) h₀ (hp i)).actual) :=
  hh.deliver (hh.stages h₀ hh.refund.proj2 (fun i => Track.read_ok (g i) (hp i)) R85.levels)

theorem upper (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => (Track.upper (g i) (hp i)).actual) :=
  hh.high Track.wide hp
end Public

theorem Given.stop (hg : Given m x g) (hp : Ready m x P)
    (M : R85.Setup) :
    Ready m x (fun i => (M.market (g i) (order (E i)) (P i)).stop) := by
  apply hg.possible.branch
  · intro J j y r ho
    have hh := (hg.ordinaryData hp).via r
    have hw (i) := (g (j i)).ordinary_spec (ho i) (order (E (j i))) (listed _) (P (j i))
    exact (hh.upper hw).change fun i => by
      rw [Setup.market,dite_eq_left (And.intro (ho i) (listed _))]
      exact (sameStop ..).symm
  intro J j y r ho
  exact (Ready.vac _ y (fun i => E (j i))).change fun i => by
    rw [Setup.market,dite_eq_right (fun h => ho i h.1)];rfl

theorem Given.completeMarket (hg : Given m x g) (hp : Ready m x P)
    (M : R85.Setup) :
    Ready m x (fun i => M.market (g i) (order (E i)) (P i)) :=
  Ready.bindBook (hg.stop hp M) (hg.books hp M)

theorem Given.row (hg : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => Orders.row (g i) (order (E i)) (P i)) :=
  hg.completeMarket hp (R85.Era.Season.Scene.fixed ())

theorem Given.front (hg : Given m x g) :
    CanCall m x (fun i => Orders.row (g i) (order (E i))) :=
  fun ⦃_ _ _⦄ r _ h => (hg.via r).row h
end Tempo.Joint
