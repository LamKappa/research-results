import RP.SF167.BoardLevels
import RP.SF167.MaskList
namespace Tempo.Joint
open scoped Classical
noncomputable section
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a c : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Parcel


open R67.Cycles

theorem Ready.minusVec {u v : ∀ i,Mask (D i)}
    (h : Ready m x (fun i => (univ : Finset (D i)))) (hu : Ready m x u) (hv : Ready m x v) :
    Ready m x (fun i => u i-v i) :=
  h.table fun ⦃_ _ _⦄ r _ hd =>
    ((h.via r).readTable (hu.via r) hd).xor ((h.via r).readTable (hv.via r) hd)

namespace Given
variable (H : Given m x g)
    {l : ∀ i,Link (V i) (D i)} {s : ∀ i,Cycles.Chart (V i) (D i)}
include H
theorem cycleLinks (hp : Ready m x P) (hq : Ready m x F) :
    Ready m x (fun i => Cycles.links (g i) (P i) (F i)) := by
  refine Ready.union ((hp.union hq).image _ ?_) (H.names.image _ ?_)
  · intro J j y r e he _
    have ht := H.ends r e he
    exact ht.proj1.zip (ht.proj2.zip (H.names.via r).zeroVec)
  intro J j y r d hd _
  have ht := H.ask r d hd
  exact ht.proj1.zip (ht.proj2.zip ((H.via r).unitName hd))

omit [(i : I) → DecidableEq (E i)] in
theorem pathLabel (hl : Ready m x l) (hs : Ready m x s) :
    Ready m x (fun i => Cycles.mark (s i) (l i)) :=
  H.names.minusVec (H.names.plusVec (H.points.readTable hs hl.proj1).proj2 hl.proj2.proj2)
    (H.points.readTable hs hl.proj2.proj1).proj2

omit [(i : I) → DecidableEq (E i)] in
theorem unionStep (hl : Ready m x l) (hs : Ready m x s) :
    Ready m x (fun i => Cycles.combine (l i) (s i)) := by
  have ht := H.pathLabel hl hs
  have ha := H.points.readTable hs hl.proj1
  have hb := H.points.readTable hs hl.proj2.proj1
  apply H.points.table
  intro J j y r v hv
  have he := (H.points.via r).readTable (hs.via r) hv
  exact (he.proj1.eq (hb.proj1.via r)).ite ((ha.proj1.via r).zip
    ((H.names.via r).plusVec (ht.via r) he.proj2)) he

omit [(i : I) → DecidableEq (E i)] in
theorem pathTable {L : ∀ i,List (Link (V i) (D i))} (hl : Ready m x L) :
    Ready m x (fun i => Cycles.scan (L i)) := by
  have hb : Ready m x (fun i => Cycles.blank (V i) (D i)) :=
    H.points.table fun ⦃_ _ _⦄ r _ ha => ha.zip (H.names.via r).zeroVec
  have hv : Ready m x (fun _ => (univ : Finset Bit)) := Ready.fixed ..
  have hc := Capped.table H.points ((Capped.uni H.points).pair
    (Capped.table H.names (Capped.uni hv)))
  have ht : Tame m x (fun i => Cycles.blank (V i) (D i)) L (fun _ => Cycles.combine) :=
    hc.tame (fun _ _ _ _ => ⟨trivial,fun _ => trivial⟩)
  exact hl.induct hb ht (fun r _ _ ha hb _ => (H.via r).unionStep ha hb)

theorem compressed (hp : Ready m x P) (hq : Ready m x F) :
    Ready m x (fun i => Cycles.masks (g i) (P i) (F i)) := by
  have hl := H.cycleLinks hp hq
  have ht := H.pathTable hl.serial
  exact hl.image _ (fun r _ ha _ => (H.via r).pathLabel ha (ht.via r))
end Given

end
end Tempo.Joint
