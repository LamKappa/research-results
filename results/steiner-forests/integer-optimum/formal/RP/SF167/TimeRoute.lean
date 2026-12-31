import RP.SF167.TimeTable
import RP.SF167.Travel
import RP.SF167.DistanceFilter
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

open R67.Net R67.Net.Band R67.Net.Band.Desk
variable {q : ∀ i,V i → V i → ℚ} {z : ∀ i,V i → V i → Note (V i) ℚ}
    {l : ∀ i, Note (V i) ℚ}

instance noteCode (A : Type) [QCode A] : QCode (Note A ℚ) where
  word t := word (t.trace,t.fee)
  sep := by
    intro t u h
    have he := QCode.sep h
    cases t;cases u
    simp_all

omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] in
theorem Ready.note {l : ∀ i,List (V i × V i)} {t : I → ℚ}
    (hl : Ready m x l) (ht : Ready m x t) : Ready m x (fun i => Note.mk (l i) (t i)) := hl.zip ht

omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] in
theorem Ready.splitNote (hl : Ready m x l) :
    Ready m x (fun i => ((l i).trace,(l i).fee)) := hl

omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] in
theorem Ready.fees (hl : Ready m x l) : Ready m x (fun i => (l i).fee) := hl.splitNote.proj2

omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] in
theorem Ready.traces (hl : Ready m x l) : Ready m x (fun i => (l i).trace) := hl.splitNote.proj1

namespace Given

omit [(i : I) → DecidableEq (D i)] in
theorem can (hg : Given m x g) (hp : Ready m x P) (ha : Ready m x a) (hb : Ready m x b) :
    Judge m x (fun i => Desk.can (g i) (P i) (a i) (b i) = true) :=
  (hg.walk hp ha hb).iff fun _ => (can_test ..).symm

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] in
theorem prepay (hg : Given m x g) (hp : Ready m x P) :
    Given m x (fun i => Parcel.prepaid (g i) (P i)) :=
  ⟨hg.points,hg.edges,hg.names,hg.ends,hg.ask,
    fun ⦃_ _ _⦄ r a ha => (ha.setMem (hp.via r)).ite (Ready.fixed _ _ 0) (hg.cost r a ha),
    hg.codeV,hg.codeE⟩

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem connection (hg : Given m x g) (he : Ready m x e) (ha : Ready m x a) (hb : Ready m x b) :
    Judge m x (fun i => (g i).ends (e i)=(a i,b i) ∨ (g i).ends (e i)=(b i,a i)) :=
  let ht := hg.ends.atValue he
  (ht.eq (ha.zip hb)).or (ht.eq (hb.zip ha))

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem base (hg : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => baseCost (g i) (P i)) := by
  apply hg.points.square hg.points
  intro J j y r a b ha hb
  unfold baseCost
  apply Ready.minimum
  let s := hg.via r
  apply (hg.bill hp |>.via r).insert
  apply Ready.image _ _ (fun q e he _ => s.cost q e he)
  exact (hp.via r).keep _ fun q _ he _ => (s.via q).connection he (ha.via q) (hb.via q)

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem first (hg : Given m x g) (hq : Ready m x q) :
    Ready m x (fun i => Note.seed (q i)) := by
  apply hg.points.square hg.points
  intro J j y r a b ha hb
  let u := hg.points.via r
  have hr := (hq.via r).cell u u ha hb
  exact (ha.eq hb).ite ((Ready.nil m y _).note (Ready.fixed _ _ 0))
    (((ha.zip hb).cons (Ready.nil ..)).note hr)

omit [(i : I) → DecidableEq (D i)] in
theorem relax (hg : Given m x g) (hp : Ready m x P) (hq : Ready m x q) (hz : Ready m x z) :
    Ready m x (fun i => Note.relaxStep (q i) (@Finset.serial _ (g i).data.codeV univ)
      (Desk.can (g i) (P i)) (z i)) := by
  apply hg.points.square hg.points
  intro J j y r a b ha hb
  have hs := hg.via r
  have hu := hs.points
  have hl := hu.serial.filterBool (fun i => Desk.can (g (j i)) (P (j i)) (a i))
    fun t _ hv _ => (hs.via t).can (hp.via (r.comp t)) (ha.via t) hv
  have hi := (hg.first hq |>.via r).cell hu hu ha hb
  have he := hl.map (fun i v => Note.front (q (j i)) (a i) v (z (j i) v (b i))) (by
    intro K k u t v hv _
    have h1 := (hz.via (r.comp t)).cell (hu.via t) (hu.via t) hv (hb.via t)
    have h2 := (hq.via (r.comp t)).cell (hu.via t) (hu.via t) (ha.via t) hv
    exact (((ha.via t).zip hv).cons h1.traces).note (h2.add h1.fees))
  have hfee : CanCall m y (fun i => Note.fee (V:=V (j i)) (R:=ℚ)) :=
    fun ⦃_ _ _⦄ _ _ hv => hv.fees
  exact (he.cheapest hfee hi).change fun i => by rw [hg.codeV];rfl

end Given
end Tempo
