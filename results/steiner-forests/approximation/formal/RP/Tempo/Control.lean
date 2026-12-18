import RP.Tempo.ReceiptRows
namespace Tempo
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R85.Pack R85.Orders R85.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}

open R85.Matrix
variable {A : ∀ i,Finset (Fin (M i).count)} {l : ∀ i,V i → Bit}
    {front : ∀ i,R85.Front (E i) (D i)}
    {rows : ∀ i,R85.Matrix.Rows (R85.Matrix.Id (E i) (D i))}


theorem Ready.moveId (E D : I → Type) [∀ i,QCode (E i)] [∀ i,QCode (D i)] [∀ i,Fintype (D i)]
    (ht : Ready m x t) : CanCall m x (fun i =>
      R85.Matrix.Id.child (E:=E i) (D:=D i) (t i)) :=
  fun ⦃_ _ _⦄ r _ h => (ht.via r).child h

namespace Given
variable (hg : Given m x g) (hp : Ready m x P) (hf : CanCall m x front)
include hg hp

omit [(i : I) → DecidableEq (D i)] in
theorem limits :
    Ready m x (fun i => R85.Matrix.limits (g i) (order (E i)) (P i)) := by
  have hh := hg.ordinaryData hp
  apply hh.labels.each
  intro J j y r a ha
  have ht := (ha.rebate (fun i => E (j i))).var
  have he := (hh.via r).exposure ha
  exact ((Ready.literal m y _ 0).line ht).cons (ht.line (he.constant _)).unit

include hf

omit [(i : I) → DecidableEq (D i)] in
theorem control :
    Ready m x (fun i => R85.Matrix.control (g i) (front i) (order (E i)) (P i)) := by
  let X := fun i => R85.Matrix.Id (E i) (D i)
  have hY := (hg.ordinaryData hp).volume
  have ht := hg.current
  have hz := (Ready.ceiling m x E D).var
  have hl := (Ready.fixed m x R85.k).times hz
  have h₁ := hz.line (hY.constant X)
  have hc := ((Ready.fixed m x (2*R85.u)).mul hY).constant X
  have hw := (Ready.fixed m x haltWeight).times ht
  have hm := (Ready.fixed m x (quoteSlack*R85.k)).mul hY
  have h₂ := ((hg.bill (hf.atValue hp).register.proj1).constant X).line
    (((hc.plus hw).plus hl).shift hm)
  have ha := (hl.shift (hg.received hp hf)).plus
    ((Ready.fixed m x (-R85.J)).times (hg.earnings hp hf))
  have hb := ((Ready.fixed m x (2*R85.u)).times
    (ht.shift hY.negate)).plus ((Ready.fixed m x compErr).times ht)
  exact h₁.cons (h₂.cons (ha.line hb).unit)

theorem gate (ht : Ready m x t) :
    Ready m x (fun i => R85.Matrix.gate (g i) (front i) (order (E i)) (P i) (t i)) := by
  apply Ready.append
  · apply hg.edges.each
    intro J j y r _ he
    have hu := he.edgeVar (fun i => D (j i))
    exact (((ht.via r).child hu).var.line hu.var).unit
  have hw := hg.current
  exact (((hw.rename (ht.moveId E D)).plus (hg.repayment hp hf ht)).line hw).unit
end Given
end Tempo
