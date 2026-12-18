import RP.Tempo.Fields
namespace Tempo
open QCode Finset R85 Linear Write
variable {I : Type} {n d : I → ℕ} {m : Scale} {x : I → Word}
    {s : ∀ i,Mask (Fin (d i))}
    {a : ∀ i,Tip (Fin (n i)) (Fin (d i))}
    {u : ∀ i,R85.Matrix.Id (Fin (n i)) (Fin (d i))}
    {r : ∀ i,R85.Matrix.Form (R85.Matrix.Id (Fin (n i)) (Fin (d i)))}
    {row : ∀ i,R85.Matrix.Line (R85.Matrix.Id (Fin (n i)) (Fin (d i)))}
    {problem : ∀ i,R85.Matrix.Problem (Fin (n i)) (Fin (d i))}
    {t : I → Slot} {q : I → ℚ}


theorem Ready.numeral (hn : Ready m x n) :
    Ready m x (fun i => Write.numeral (n i)) :=
  (Ready.fixed m x (0:ℚ)).zip hn.coe
theorem Ready.rational (hq : Ready m x q) :
    Ready m x (fun i => Write.rational (q i)) :=
  (Ready.fixed m x (1:ℚ)).zip hq

theorem Ready.prefixSlot (ht : Ready m x t) :
    Ready m x (fun i => Write.slot (t i)) :=
  (Ready.fixed _ _ (Write.tag true false true)).append ht.value.numeral.unit

theorem Ready.maskBits (hd : Meter m x d) (hs : Ready m x s) :
    Ready m x (fun i => Wire.word (s i)) :=
  hd.ofFn fun ⦃_ _ _⦄ r _ ha =>
    (((hd.ids.via r).readTable (hs.via r) ha).eq (Ready.fixed _ _ (1:Bit))).bit

theorem Ready.symbols {l : I → List Bool} (hl : Ready m x l) :
    Ready m x (fun i => (l i).map Write.digit) :=
  hl.map (fun _ => Write.digit) fun _ _ ha _ =>
    (Ready.fixed _ _ (2:ℚ)).zip
      (ha.flag.ite (Ready.fixed _ _ 1) (Ready.fixed _ _ 0))

theorem Ready.endKey (hd : Meter m x d) (ha : Ready m x a) :
    Ready m x (fun i => Write.endKey (a i)) := by
  apply ha.bySum
  · exact fun _ _ he h => ((Ready.fixed _ _ (Write.tag false false false)).append
      he.value.numeral.unit).change fun i => by rw [h];rfl
  intro J j y u b hb h
  apply hb.bySum
  · exact fun _ _ he e => ((Ready.fixed _ _ (Write.tag false false true)).append
      he.value.numeral.unit).change fun i => by rw [h,e];rfl
  intro K k w v c hc e
  apply hc.bySum
  · exact fun _ _ he ht => ((Ready.fixed _ _ (Write.tag false true false)).append
      (he.proj1.value.numeral.cons he.proj2.value.numeral.unit)).change
      fun i => by rw [h,e,ht];rfl
  intro L l z f p hp ht
  apply hp.bySum
  · exact fun r _ hs he => ((Ready.fixed _ _ (Write.tag false true true)).append
      (Ready.maskBits (hd.via (((u.comp v).comp f).comp r)) hs).symbols).change
        fun i => by rw [h,e,ht,he];rfl
  exact fun _ _ _ he => (Ready.fixed _ _ (Write.tag true false false)).change
    fun i => by rw [h,e,ht,he];rfl

theorem Ready.key (hd : Meter m x d) (hu : Ready m x u) :
    Ready m x (fun i => Write.key (u i)) :=
  (hu.columnFields.proj1.concatMap (fun _ => Write.slot) fun _ _ ht _ => ht.prefixSlot).append
    (Ready.endKey hd hu.columnFields.proj2)

theorem Ready.many {A : I → Type} [∀ i,QCode (A i)] {l : ∀ i,List (A i)}
    (hl : Ready m x l) (f : ∀ i,A i → List Token)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},Refines m x y j →
      ∀ a : ∀ t,A (j t),Ready m y a → Ready m y (fun i => f (j i) (a i))) :
    Ready m x (fun i => Write.many (f i) (l i)) :=
  (hl.concatMap _ fun u a ha _ =>
    (Ready.fixed _ _ (Write.digit true)).cons (body u a ha)).append
      (Ready.fixed _ _ [Write.digit false])

theorem Ready.expr (hd : Meter m x d) (hr : Ready m x r) :
    Ready m x (fun i => Write.expr (r i)) :=
  hr.components.proj1.rational.cons
    (hr.components.proj2.many _ fun u _ ht =>
      (Ready.key (hd.via u) ht.proj1).append ht.proj2.rational.unit)

theorem Ready.outputFields (hd : Meter m x d) (hp : Ready m x problem) :
    Ready m x (fun i => Write.table (problem i)) :=
  (Ready.expr hd hp.pairLP.proj1).append (hp.pairLP.proj2.many _ fun u _ he =>
    (Ready.expr (hd.via u) he.sides.proj1).append (Ready.expr (hd.via u) he.sides.proj2))
end Tempo

namespace Tempo.Source.Sheet
open QCode R85 Input

noncomputable def labels (p : Sheet) := Write.table p.matrix

theorem fields (m : Scale) : Ready m supply labels := by
  have ht : Meter m supply (fun p => p.a.needs.length) :=
    (given m).names.totalCount.change fun p => Fintype.card_fin _
  exact Ready.outputFields ht (explicit m)

end Tempo.Source.Sheet
