import RP.SF167.TimePapers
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


instance printedCode {V E : Type} [QCode V] [QCode E] [Fintype V] :
    QCode (Desk.Printed V E) where
  word b := word (b.toll,b.file,b.quotes)
  sep := by
    intro a b h
    have he := QCode.sep h
    cases a;cases b;simp_all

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
end Tempo
