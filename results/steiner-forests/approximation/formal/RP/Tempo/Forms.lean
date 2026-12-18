import RP.Tempo.Column
namespace Tempo
open QCode Finset R85 R85.Matrix
variable {I : Type} {X T : I → Type} [∀ i,QCode (X i)] [∀ i,QCode (T i)]
    {m : Scale} {x : I → Word} {z : ∀ i,X i} {c t : I → ℚ}
    {f g : ∀ i,R85.Matrix.Form (X i)} {r : ∀ i,R85.Matrix.Line (X i)}
    {l : ∀ i,R85.Matrix.Rows (X i)} {A : ∀ i,Finset (T i)}
    {v : ∀ i,T i → X i} {u : ∀ i,T i → ℚ}

theorem Ready.constant (X : I → Type) [∀ i,QCode (X i)] (hc : Ready m x c) :
    Ready m x (fun i => Form.constant (X:=X i) (c i)) :=
  hc.zip (Ready.nil ..)

theorem Ready.literal (m : Scale) (x : I → Word) (X : I → Type) [∀ i,QCode (X i)] (c : ℚ) :
    Ready m x (fun i => Form.constant (X:=X i) c) :=
  (Ready.fixed _ _ c).constant _

theorem Ready.var (hz : Ready m x z) :
    Ready m x (fun i => Form.var (z i)) :=
  (Ready.fixed m x (0:ℚ)).zip (hz.zip (Ready.fixed _ _ (1:ℚ))).unit

theorem Ready.components (hf : Ready m x f) :
    Ready m x (fun i => ((f i).base,(f i).terms)) := hf

theorem Ready.shift (hf : Ready m x f) (ht : Ready m x t) :
    Ready m x (fun i => (f i).shift (t i)) :=
  (hf.components.proj1.add ht).zip hf.components.proj2

theorem Ready.plus (hf : Ready m x f) (hg : Ready m x g) :
    Ready m x (fun i => (f i).plus (g i)) :=
  (hf.components.proj1.add hg.components.proj1).zip
    (hf.components.proj2.append hg.components.proj2)

theorem Ready.times (hc : Ready m x c) (hf : Ready m x f) :
    Ready m x (fun i => Form.times (c i) (f i)) :=
  (hc.mul hf.components.proj1).zip
    (hf.components.proj2.map _ fun r _ ht _ => ht.proj1.zip ((hc.via r).mul ht.proj2))

theorem Ready.rename {σ : ∀ i,X i → X i} (hf : Ready m x f) (hσ : CanCall m x σ) :
    Ready m x (fun i => (f i).rename (σ i)) :=
  hf.components.proj1.zip (hf.components.proj2.map _ fun r _ ht _ =>
    (hσ r _ ht.proj1).zip ht.proj2)

theorem Ready.weighted (ha : Ready m x A) (hv : CanCall m x v) (hu : CanCall m x u) :
    Ready m x (fun i => Form.sum (A i) (v i) (u i)) :=
  (Ready.fixed m x (0:ℚ)).zip
    (ha.serial.map _ fun r a ht _ => (hv r a ht).zip (hu r a ht))

theorem Ready.line (hf : Ready m x f) (hg : Ready m x g) :
    Ready m x (fun i => (⟨f i,g i⟩ : R85.Matrix.Line (X i))) := hf.zip hg
theorem Ready.sides (hr : Ready m x r) :
    Ready m x (fun i => ((r i).left,(r i).right)) := hr

theorem Ready.renamed {σ : ∀ i,X i → X i} (hl : Ready m x l) (hσ : CanCall m x σ) :
    Ready m x (fun i => R85.Matrix.renamed (σ i) (l i)) :=
  hl.map _ fun r _ ha _ => (ha.sides.proj1.rename (hσ.via r)).line
    (ha.sides.proj2.rename (hσ.via r))

theorem Ready.each (ha : Ready m x A) (f : ∀ i,T i → R85.Matrix.Rows (X i))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ a : ∀ t,T (j t),Ready m y a → Ready m y (fun i => f (j i) (a i))) :
    Ready m x (fun i => R85.Matrix.each (A i) (f i)) :=
  ha.serial.concatMap f (fun r a hh _ => body r a hh)

theorem Ready.oneBit {b : I → Bit} (hb : Ready m x b) :
    Ready m x (fun i => R85.oneBit (b i)) :=
  (hb.eq (Ready.fixed m x 0)).ite (Ready.fixed ..) (Ready.fixed ..)
end Tempo
