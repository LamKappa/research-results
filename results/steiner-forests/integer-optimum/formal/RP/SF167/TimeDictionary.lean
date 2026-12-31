import RP.SF167.TimeReplay
import RP.SF167.Dictionary
namespace Tempo
open Finset QCode R67
def stampParts {V : Type} (z : Stamp V) := (z.cut,z.start,z.len)
instance stampCode (V : Type) [Fintype V] [QCode V] : QCode (Stamp V) where
  word z := word (stampParts z)
  sep := by
    intro z u he
    have h := QCode.sep he
    cases z
    cases u
    simp_all [stampParts]
end Tempo
namespace Tempo.Sweep
open QCode Finset R67 Function
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
 (g : Net V E D) (es : List E)

theorem entries (h : History E) (P : Finset E) (s : ℚ) :
    ((report h P s).map (fun a => g.batch a.1 a.2.2.1 a.2.2.2)).flatten=g.records h P s := by
  induction h generalizing P s with
  | done => rfl
  | tick e v t ih => rw [report,List.map_cons,List.flatten_cons,ih,Net.records]

omit [DecidableEq V] [Fintype V] in
theorem joined (h : History E) (P : Finset E) (s : ℚ) (a b : V) :
    ((report h P s).map (fun z => if g.walk z.1 a b then 0 else z.2.2.2)).sum =
      g.untilJoined h P a b := by
  induction h generalizing P s with
  | done => rfl
  | tick e u h ih => rw [report,List.map_cons,List.sum_cons,ih,Net.untilJoined]

end Tempo.Sweep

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

namespace Given

omit [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] in
theorem tag (hg : Given m x g) (hs : Ready m x S) :
    Ready m x (fun i => Net.tag (S i)) :=
  hg.points.table fun ⦃_ _ _⦄ r _ ha => (hs.via r).tag ha

omit [(i : I) → DecidableEq (D i)] in
theorem batch (hg : Given m x g) (hp : Ready m x P) {s t : I → ℚ}
    (hs : Ready m x s) (ht : Ready m x t) :
    Ready m x (fun i => (g i).batch (P i) (s i) (t i)) := by
  have h0 : Judge m x (fun i => 0<t i) :=
    (ht.ratLe (Ready.fixed _ _ 0)).neg.iff fun _ => not_le
  apply h0.cases
  · let p := fun i => 0<t i
    let W := fun i : Subtype p => (g i).active (P i)
    have ht' := (hg.active hp).restrict p
    have hh := ht'.serial.map (fun i a =>
      (Net.tag a,s i.val,t i.val)) (fun r _ ha _ =>
        ((hg.restrict p).via r |>.tag ha).zip (((hs.restrict p).via r).zip ((ht.restrict p).via r)))
    refine hh.convert ?_
    intro i
    rw [Net.batch,dite_eq_left i.property,hg.codeV]
    conv_rhs => rw [← link_map stampParts _ (fun _ => rfl),List.map_map]
    rfl
  · apply (Ready.nil m _ _).change
    intro i
    rw [Net.batch,dite_eq_right i.property]

omit [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] in
theorem sig {l : ∀ i,V i → Bit} (hg : Given m x g) (hl : Ready m x l) :
    Ready m x (fun i => (g i).sig (l i)) := by
  have hw := hl.function hg.points
  apply hg.names.table
  intro J j y r d hd
  have he := hg.ask r d hd
  exact (hw r _ he.proj1).xor (hw r _ he.proj2)

end Given

namespace Public
variable {u : ∀ i,Mask (D i)}

omit [(i : I) → DecidableEq (D i)] in
theorem records (hh : Public m x g P h) :
    Ready m x (fun i => (g i).records (h i) (P i) 0) := by
  have hw := hh.trace.map (fun i v => (g i).batch v.1 v.2.2.1 v.2.2.2)
    (fun r _ hv _ => (hh.graph.via r).batch hv.proj1 hv.proj2.proj2.proj1 hv.proj2.proj2.proj2)
  exact hw.flatten.change fun _ => Sweep.entries ..

omit [(i : I) → DecidableEq (D i)] in
theorem labels (hh : Public m x g P h) :
    Ready m x (fun i => (g i).labels (P i) (h i)) := by
  apply hh.records.ids.image
  intro J j y r b hb _
  have hz := (hh.records.via r).get hb
  have hv : Ready m y (fun i => stampParts (((g (j i)).records (h (j i)) (P (j i)) 0).get (b i))) := hz
  exact (hh.graph.via r).sig hv.proj1

omit [(i : I) → DecidableEq (D i)] in
theorem exposure (hh : Public m x g P h) (hu : Ready m x u) :
    Ready m x (fun i => (g i).publicTime (P i) (h i) (u i)) := by
  have hr := hh.records
  have hf := hr.ids.keep
    (fun i b => (g i).sig ((((g i).records (h i) (P i) 0).get b).cut) = u i)
    (by
      intro J j y r b hb _
      have hz := (hr.via r).get hb
      have hv : Ready m y (fun i => stampParts
        (((g (j i)).records (h (j i)) (P (j i)) 0).get (b i))) := hz
      exact ((hh.graph.via r).sig hv.proj1).eq (hu.via r))
  apply hf.setSum
  intro J j y r b hb _
  have hv : Ready m y (fun i => stampParts
      (((g (j i)).records (h (j i)) (P (j i)) 0).get (b i))) := (hr.via r).get hb
  exact hv.proj2.proj2

omit [∀ i,DecidableEq (D i)] in
theorem waited (hh : Public m x g P h) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => (g i).untilJoined (h i) (P i) (a i) (b i)) := by
  have ht := hh.trace.map
    (fun i z => if (g i).walk z.1 (a i) (b i) then 0 else z.2.2.2)
    (fun r _ hz _ => ((hh.graph.via r).walk hz.proj1 (ha.via r) (hb.via r)).ite
      (Ready.fixed _ _ 0) hz.proj2.proj2.proj2)
  exact ht.sum.change fun _ => Sweep.joined ..
end Public
end Tempo
