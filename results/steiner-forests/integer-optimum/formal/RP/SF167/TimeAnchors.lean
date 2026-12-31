import RP.SF167.TimePhysical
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
open R67.Parcel R67.Parcel.Dispatch R67.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}
open R67.Net Bucket

open Road
variable {bs : ∀ i, Boxes (T i)} {Z : ∀ i,Finset (V i × V i)} {v : ∀ i,V i × V i}
    {keyOf : ∀ i,Bucket.key (M i)} {opt : ∀ i,Option (Bucket.key (M i))}
variable {A A' : ∀ i,Parcel.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,Dispatch.Cut (G i) × V i} {w : ∀ i,G i}


instance prefixCode {V E D T : Type} [QCode E] [QCode T] [DecidableEq E]
    (g : Net V E D) (f : T → Pouch D) (H : Finset V) :
    QCode (Parcel.Prefix g f H) where
  word P := word (P.material,P.claims)
  sep := by
    intro P Q h
    have he := QCode.sep h
    cases P; cases Q; simp_all

omit [(i : I) → QCode (V i)] [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.together (ha : Ready m x (fun i => (A i).material))
    (hb : Ready m x (fun i => (A i).claims)) : Ready m x A := ha.zip hb

omit [(i : I) → QCode (V i)] [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.witness (h : Ready m x A) :
    Ready m x (fun i => ((A i).material,(A i).claims)) := h

omit [(i : I) → QCode (V i)] [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.material (h : Ready m x A) :
    Ready m x (fun i => (A i).material) := h.witness.proj1
omit [(i : I) → QCode (V i)] [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.redeemed (h : Ready m x A) :
    Ready m x (fun i => (A i).claims) := h.witness.proj2

omit [(i : I) → QCode (V i)] [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.beginHere (m : Scale) (x : I → Word)
    (g : ∀ i,Net (V i) (E i) (D i)) (f : ∀ i,T i → Pouch (D i))
    (S : ∀ i,Finset (V i)) :
    Ready m x (fun i => beginAt (g i) (f i) (S i)) :=
  Ready.together (Ready.vac ..) (Ready.vac ..)

namespace Given
variable (hg : Given m x g)
include hg

omit [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem ticketBill (hw : Ready m x A) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Dispatch.bill (A i) (a i) (b i)) :=
  (Ready.fixed m x R67.p).mul (hg.bill (hg.moreEdges hw.material ha hb))

omit [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem pay (hw : Ready m x A) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Dispatch.pay (A i) (a i) (b i)) :=
  Ready.together (hw.material.union (hg.moreEdges hw.material ha hb)) hw.redeemed

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem feeChange (hu : CanCall m x U) (hw : Ready m x A) :
    Ready m x (fun i => Parcel.debit (U i) (A i)) :=
  ((Ready.fixed m x R67.p).mul (hg.bill hw.material)).subRat
    (hw.redeemed.setSum _ fun r a he _ => hu r a he)

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem diffFee (hu : CanCall m x U) (hw : Ready m x A) (hv : Ready m x A') :
    Ready m x (fun i => Parcel.charge (U i) (A i) (A' i)) :=
  (hg.feeChange hu hv).subRat (hg.feeChange hu hw)

omit [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem diffRoots (hs : Ready m x S) (hw : Ready m x A) (hv : Ready m x A') :
    Ready m x (fun i => Parcel.joinsPaid (A i) (A' i)) :=
  (hg.spread hw.material hs).coe.subRat (hg.spread hv.material hs).coe

omit [(i : I) → DecidableEq (D i)] in
theorem claim (hf : CanCall m x f) (hs : Ready m x S) (hw : Ready m x A) (hb : Ready m x B) :
    Ready m x (fun i => Dispatch.claim (A i) (B i)) := by
  refine Ready.together hw.material (hw.redeemed.union ?_)
  apply hb.keep
  intro J j y r a ha _
  let h := hg.via r
  have he := hf.via r
  have ht := hw.material.via r
  exact (h.known he ht ha).and (h.pin (hs.via r) ht (h.entry he ha))

omit [(i : I) → DecidableEq (D i)] in
theorem bonus (hf : CanCall m x f) (hw : Ready m x A) (ha : Ready m x a)
    (hb : Ready m x B) (hc : Ready m x c) :
    Ready m x (fun i => Parcel.bonus (A i) (a i) (B i) (c i)) := by
  have hz : Judge m x (fun i => Parcel.Visible (A i) (a i) (B i)) := by
    apply hb.anyOf
    intro J j y r v hv _
    let h := hg.via r
    exact (hv.setMem (hw.redeemed.via r)).and
      (h.walk (hw.material.via r) (ha.via r) (h.entry (hf.via r) hv))
  exact hz.ite hc (Ready.fixed ..)
end Given
end Tempo
