import RP.Tempo.Forms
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


namespace Given
variable (hg : Given m x g)
include hg
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem objective :
    Ready m x (fun i => R85.Matrix.total (g i) R85.Matrix.Id.original) :=
  hg.edges.weighted (fun ⦃_ _ _⦄ _ _ he => he.original _) hg.cost

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem current :
    Ready m x (fun i => R85.Matrix.total (g i) R85.Matrix.Id.edge) :=
  hg.edges.weighted (fun ⦃_ _ _⦄ _ _ he => he.edgeVar _) hg.cost

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem root :
    Ready m x (fun i => R85.Matrix.root (E i) (D i)) := by
  apply hg.edges.each
  intro J j y r u he
  have hz := (he.original (fun i => D (j i))).var
  have hu := (he.edgeVar (fun i => D (j i))).var
  exact (hz.line (Ready.literal m y _ 1)).cons (hu.line hz).unit

omit [(i : I) → DecidableEq (D i)] in
theorem capacity (hp : Ready m x P) (he : Ready m x e) :
    Ready m x (fun i => R85.Matrix.capacity (g i) (P i) (e i)) :=
  let ht := hg.ends.atValue he
  (hg.can hp ht.proj1 ht.proj2).ite (Ready.fixed ..) (Ready.fixed ..)

omit [(i : I) → DecidableEq (D i)] in
theorem capacities (hp : Ready m x P) :
    Ready m x (fun i => R85.Matrix.capacities (g i) (P i)) := by
  apply hg.edges.each
  intro J j y r u he
  have hz := (he.edgeVar (fun i => D (j i))).var
  have ht := (hg.via r).capacity (hp.via r) he
  exact ((Ready.literal m y _ 0).line hz).cons (hz.line (ht.constant _)).unit

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem guarded (hd : Ready m x d) :
    Ready m x (fun i => R85.Matrix.guarded (E:=E i) (d i)) := by
  apply hg.edges.each
  intro J j y r _ he
  have h₀ := (he.edgeVar (fun i => D (j i))).var
  have h₁ := ((hd.via r).flowVar he).var
  exact (((Ready.fixed m y (-1:ℚ)).times h₀).line h₁).cons (h₁.line h₀).unit

omit [(i : I) → DecidableEq (D i)] in
theorem flowMark (hp : Ready m x P) (ha : Ready m x a) :
    CanCall m x (fun i => R85.Matrix.mark (g i) (P i) (a i)) := by
  have ht := hg.points.keep (fun i v => Band.Desk.can (g i) (P i) v (a i)=true)
    (fun r _ h _ => (hg.via r).can (hp.via r) h (ha.via r))
  exact fun ⦃_ _ _⦄ r _ hb => (ht.via r).tag hb

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem delta (hl : CanCall m x l) :
    CanCall m x (fun i => (g i).delta (l i)) := by
  intro J j y r a ha
  have ht := hg.ends r a ha
  exact (hl r _ ht.proj1).oneBit.subRat (hl r _ ht.proj2).oneBit

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem required (hl : CanCall m x l) (hd : Ready m x d) :
    Ready m x (fun i => (g i).required (l i) (d i)) :=
  let ht := hg.ask.atValue hd
  (hl.atValue ht.proj1).oneBit.subRat (hl.atValue ht.proj2).oneBit

omit [(i : I) → DecidableEq (D i)] in
theorem conservation (hp : Ready m x P) (hd : Ready m x d) :
    Ready m x (fun i => R85.Matrix.conservation (g i) (P i) (d i)) := by
  apply hg.points.each
  intro J j y r _ hv
  have h := hg.via r
  have hm := h.flowMark (hp.via r) hv
  have ht := (h.required hm (hd.via r)).constant (fun i => R85.Matrix.Id (E (j i)) (D (j i)))
  have hu := h.edges.weighted (v:=fun i => R85.Matrix.Id.flow (d (j i)))
    (fun ⦃_ _ _⦄ t _ he => (hd.via (r.comp t)).flowVar he) (h.delta hm)
  exact (ht.line hu).cons (hu.line ht).unit

omit [(i : I) → DecidableEq (D i)] in
theorem supports (hp : Ready m x P) :
    Ready m x (fun i => R85.Matrix.supports (g i) (P i)) :=
  (hg.capacities hp).append (hg.names.each _ fun r _ hd =>
    ((hg.via r).guarded hd).append ((hg.via r).conservation (hp.via r) hd))

end Given
end Tempo
