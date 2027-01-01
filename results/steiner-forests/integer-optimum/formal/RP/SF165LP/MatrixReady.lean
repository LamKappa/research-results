import RP.SF165LP.MatrixDefs
import RP.SF167.SyncFile

/-! Uniform key generation on both resource scales. The finite slot
alphabet and its codebook are fixed before the input. -/
namespace R65.Journal
open R67 Tempo.Linear
variable {E D : Type}

theorem separate_down (l : List R67.Slot) (u : Key E D) :
    separate (l.foldr R67.Matrix.Id.child u) =
      (l ++ (separate u).1,(separate u).2) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [List.foldr_cons,separate,ih,List.cons_append]

theorem separate_emb (j : Sale.Slot) (u : Key E D) :
    separate (emb j u) = (zeroCode :: (bits j ++ (separate u).1),(separate u).2) := by
  rw [emb,separate,separate_down]

end R65.Journal

namespace Tempo.Joint
open QCode Finset R65.Journal
variable {I : Type} {E D : I → Type}
    [∀ i,QCode (E i)] [∀ i,QCode (D i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {t : I → R65.Sale.Slot}
    {u : ∀ i,Key (E i) (D i)}

theorem Ready.embId (ht : Ready m x t) (hu : Ready m x u) :
    Ready m x (fun i => emb (t i) (u i)) := by
  have hl := (Ready.fixed m x (univ:Finset R65.Sale.Slot)).readTable
    (Ready.fixed m x R65.Journal.bits) ht
  have hd := (Ready.fixed m x zeroCode).cons (hl.append hu.columnFields.proj1)
  exact (hd.zip hu.columnFields.proj2).change fun i => (separate_emb (t i) (u i)).symm

theorem Ready.moveEmb (E D : I → Type) [∀ i,QCode (E i)] [∀ i,QCode (D i)] [∀ i,Fintype (D i)]
    (ht : Ready m x t) : CanCall m x (fun i => emb (E:=E i) (D:=D i) (t i)) :=
  fun ⦃_ _ _⦄ r _ h => (ht.via r).embId h

end Tempo.Joint
