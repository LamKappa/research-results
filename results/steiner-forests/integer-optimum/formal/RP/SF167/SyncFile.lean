import RP.SF167.WriteData

/-! Column -/

namespace Tempo.Joint
open QCode Finset R67
variable {I : Type} {E D : I → Type}
    [∀ i,QCode (E i)] [∀ i,QCode (D i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {d : ∀ i,D i} {e : ∀ i,E i}
    {σ : ∀ i,Mask (D i)} {t : I → Slot}
    {r : ∀ i,R67.Matrix.Id (E i) (D i)}
    {f g : ∀ i,R67.Matrix.Form (R67.Matrix.Id (E i) (D i))}
    {l : ∀ i,R67.Matrix.Rows (R67.Matrix.Id (E i) (D i))}
    {c : I → ℚ}
open Linear

theorem Ready.columnFields (hr : Ready m x r) :
    Ready m x (fun i => separate (r i)) := hr

theorem Ready.tip {p : ∀ i,Tip (E i) (D i)}
    (ht : Ready m x p) (he : ∀ i,separate (r i)=([],p i)) :
    Ready m x r :=
  show Ready m x (fun i => separate (r i)) from
    ((Ready.nil m x (fun _ => Slot)).zip ht).change fun i => (he i).symm

theorem Ready.original (D : I → Type) [∀ i,QCode (D i)] [∀ i,Fintype (D i)]
    (he : Ready m x e) :
    Ready m x (fun i => R67.Matrix.Id.original (D:=D i) (e i)) := by
  apply Ready.tip (p:=fun i => Sum.inl (e i))
  · exact he.left _
  intro i;rfl

theorem Ready.edgeVar (D : I → Type) [∀ i,QCode (D i)] [∀ i,Fintype (D i)]
    (he : Ready m x e) :
    Ready m x (fun i => R67.Matrix.Id.edge (D:=D i) (e i)) := by
  apply Ready.tip (p:=fun i => Sum.inr (.inl (e i)))
  · exact (he.left _).right _
  intro i;rfl

theorem Ready.flowVar (hd : Ready m x d) (he : Ready m x e) :
    Ready m x (fun i => R67.Matrix.Id.flow (d i) (e i)) := by
  apply Ready.tip (p:=fun i => Sum.inr (.inr (.inl (d i,e i))))
  · exact (((hd.zip he).left _).right _).right _
  intro i;rfl

theorem Ready.rebate (E : I → Type) [∀ i,QCode (E i)] (ha : Ready m x σ) :
    Ready m x (fun i => R67.Matrix.Id.refund (E:=E i) (σ i)) := by
  apply Ready.tip (p:=fun i => Sum.inr (.inr (.inr (.inl (σ i)))))
  · exact (((ha.left _).right _).right _).right _
  intro i;rfl

theorem Ready.ceiling (m : I → Scale) (x : I → Word) (E D : I → Type)
    [∀ i,QCode (E i)] [∀ i,QCode (D i)] [∀ i,Fintype (D i)] :
    Ready m x (fun i => R67.Matrix.Id.top (E:=E i) (D:=D i)) := by
  apply Ready.tip (p:=fun _ => Sum.inr (.inr (.inr (.inr false))))
  · exact ((((Ready.fixed m x false).right _).right _).right _).right _
  intro i;rfl

theorem Ready.child (ht : Ready m x t) (hr : Ready m x r) :
    Ready m x (fun i => R67.Matrix.Id.child (t i) (r i)) :=
  (ht.cons hr.columnFields.proj1).zip hr.columnFields.proj2
end Tempo.Joint

/-! Forms -/
namespace Tempo.Joint
open QCode Finset R67 R67.Matrix
variable {I : Type} {X T : I → Type} [∀ i,QCode (X i)] [∀ i,QCode (T i)]
    {m : I → Scale} {x : I → Word} {z : ∀ i,X i} {c t : I → ℚ}
    {f g : ∀ i,R67.Matrix.Form (X i)} {r : ∀ i,R67.Matrix.Line (X i)}
    {l : ∀ i,R67.Matrix.Rows (X i)} {A : ∀ i,Finset (T i)}
    {v : ∀ i,T i → X i} {u : ∀ i,T i → ℚ}

theorem Ready.constant (X : I → Type) [∀ i,QCode (X i)] (hc : Ready m x c) :
    Ready m x (fun i => Form.constant (X:=X i) (c i)) :=
  hc.zip (Ready.nil ..)

theorem Ready.literal (m : I → Scale) (x : I → Word) (X : I → Type) [∀ i,QCode (X i)] (c : ℚ) :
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
    Ready m x (fun i => (⟨f i,g i⟩ : R67.Matrix.Line (X i))) := hf.zip hg

theorem Ready.sides (hr : Ready m x r) :
    Ready m x (fun i => ((r i).left,(r i).right)) := hr

theorem Ready.renamed {σ : ∀ i,X i → X i} (hl : Ready m x l) (hσ : CanCall m x σ) :
    Ready m x (fun i => R67.Matrix.renamed (σ i) (l i)) :=
  hl.map _ fun r _ ha _ => (ha.sides.proj1.rename (hσ.via r)).line
    (ha.sides.proj2.rename (hσ.via r))

theorem Ready.each (ha : Ready m x A) (f : ∀ i,T i → R67.Matrix.Rows (X i))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ a : ∀ t,T (j t),Ready (m ∘ j) y a → Ready (m ∘ j) y (fun i => f (j i) (a i))) :
    Ready m x (fun i => R67.Matrix.each (A i) (f i)) :=
  ha.serial.concatMap f (fun r a hh _ => body r a hh)

theorem Ready.oneBit {b : I → Bit} (hb : Ready m x b) :
    Ready m x (fun i => R67.oneBit (b i)) :=
  (hb.eq (Ready.fixed m x 0)).ite (Ready.fixed ..) (Ready.fixed ..)
end Tempo.Joint

/-! FlowMatrix -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Pack R67.Orders R67.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}
open R67.Matrix
variable {A : ∀ i,Finset (Fin (M i).count)} {l : ∀ i,V i → Bit}
    {front : ∀ i,R67.Front (E i) (D i)}
    {rows : ∀ i,R67.Matrix.Rows (R67.Matrix.Id (E i) (D i))}
namespace Given
variable (hg : Given m x g)
include hg
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem objective :
    Ready m x (fun i => R67.Matrix.total (g i) R67.Matrix.Id.original) :=
  hg.edges.weighted (fun ⦃_ _ _⦄ _ _ he => he.original _) hg.cost
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem current :
    Ready m x (fun i => R67.Matrix.total (g i) R67.Matrix.Id.edge) :=
  hg.edges.weighted (fun ⦃_ _ _⦄ _ _ he => he.edgeVar _) hg.cost
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem root :
    Ready m x (fun i => R67.Matrix.root (E i) (D i)) := by
  apply hg.edges.each
  intro J j y r u he
  have hz := (he.original (fun i => D (j i))).var
  have hu := (he.edgeVar (fun i => D (j i))).var
  exact (hz.line (Ready.literal _ y _ 1)).cons (hu.line hz).unit
omit [(i : I) → DecidableEq (D i)] in
theorem capacity (hp : Ready m x P) (he : Ready m x e) :
    Ready m x (fun i => R67.Matrix.capacity (g i) (P i) (e i)) :=
  let ht := hg.ends.atValue he
  (hg.can hp ht.proj1 ht.proj2).ite (Ready.fixed ..) (Ready.fixed ..)
omit [(i : I) → DecidableEq (D i)] in
theorem capacities (hp : Ready m x P) :
    Ready m x (fun i => R67.Matrix.capacities (g i) (P i)) := by
  apply hg.edges.each
  intro J j y r u he
  have hz := (he.edgeVar (fun i => D (j i))).var
  have ht := (hg.via r).capacity (hp.via r) he
  exact ((Ready.literal _ y _ 0).line hz).cons (hz.line (ht.constant _)).unit
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem guarded (hd : Ready m x d) :
    Ready m x (fun i => R67.Matrix.guarded (E:=E i) (d i)) := by
  apply hg.edges.each
  intro J j y r _ he
  have h₀ := (he.edgeVar (fun i => D (j i))).var
  have h₁ := ((hd.via r).flowVar he).var
  exact (((Ready.fixed (m ∘ j) y (-1:ℚ)).times h₀).line h₁).cons (h₁.line h₀).unit
omit [(i : I) → DecidableEq (D i)] in
theorem flowMark (hp : Ready m x P) (ha : Ready m x a) :
    CanCall m x (fun i => R67.Matrix.mark (g i) (P i) (a i)) := by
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
    Ready m x (fun i => R67.Matrix.conservation (g i) (P i) (d i)) := by
  apply hg.points.each
  intro J j y r _ hv
  have h := hg.via r
  have hm := h.flowMark (hp.via r) hv
  have ht := (h.required hm (hd.via r)).constant (fun i => R67.Matrix.Id (E (j i)) (D (j i)))
  have hu := h.edges.weighted (v:=fun i => R67.Matrix.Id.flow (d (j i)))
    (fun ⦃_ _ _⦄ t _ he => (hd.via (r.comp t)).flowVar he) (h.delta hm)
  exact (ht.line hu).cons (hu.line ht).unit
omit [(i : I) → DecidableEq (D i)] in
theorem supports (hp : Ready m x P) :
    Ready m x (fun i => R67.Matrix.supports (g i) (P i)) :=
  (hg.capacities hp).append (hg.names.each _ fun r _ hd =>
    ((hg.via r).guarded hd).append ((hg.via r).conservation (hp.via r) hd))
end Given
end Tempo.Joint

/-! ReceiptRows -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Pack R67.Orders R67.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}
open R67.Matrix
variable {A : ∀ i,Finset (Fin (M i).count)} {l : ∀ i,V i → Bit}
    {front : ∀ i,R67.Front (E i) (D i)}
    {rows : ∀ i,R67.Matrix.Rows (R67.Matrix.Id (E i) (D i))}
namespace Given
variable (hg : Given m x g)
include hg
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem safe (hm : Ready m x M) (ha : Ready m x A) (hu : Ready m x u) :
    Ready m x (fun i => Bid.safe (M i).bid (A i) (u i)) := by
  have ht := (hm.bidAt.atValue hu).bidFields.proj2.proj2
  refine (ht.keep (fun i a => ∀ j ∈ A i,j ≠ u i → ¬((M i).bid j).seen a) ?_).change
    (fun i => by ext;simp only [Bid.safe,mem_filter])
  intro J j y r _ hs _
  apply (ha.via r).forAll
  intro K k w q a hv _
  have he := r.comp q
  exact (hv.ne (hu.via he)).imp
    ((hg.via he).sees (hs.via q) (hm.bidAt he a hv)).neg
omit [(i : I) → DecidableEq (V i)] in
theorem secure (hm : Ready m x M) (ha : Ready m x A) :
    Ready m x (fun i => Bid.secure (M i).bid (A i)) := by
  have hb := ha.biUnion (fun i u => ((M i).bid u).buy)
    (fun r _ h _ => (hm.bidAt r _ h).bidFields.proj1)
  have hc := ha.biUnion (fun i u => ((M i).bid u).masks)
    (fun r _ h _ => (hm.bidAt r _ h).bidFields.proj2.proj1)
  have hs := ha.biUnion (fun i => Bid.safe (M i).bid (A i))
    (fun r _ h _ => (hg.via r).safe (hm.via r) (ha.via r) h)
  exact hb.bid hc hs

theorem invoice (hp : Ready m x P) (hf : CanCall m x front) (ht : Ready m x t) :
    Ready m x (fun i => R67.Matrix.receipts (g i) (front i) (order (E i)) (P i) (t i)) :=
  let hm := hf.atValue hp
  hg.secure hm (hm.chosen ((hg.ordinaryData hp).rounded hm) ht)

theorem bookedSet (hp : Ready m x P) (hf : CanCall m x front) (ht : Ready m x t) :
    Ready m x (fun i => R67.Matrix.booked (g i) (front i) (order (E i)) (P i) (t i)) :=
  hp.union (hg.invoice hp hf ht).bidFields.proj1

theorem repayment (hp : Ready m x P) (hf : CanCall m x front) (ht : Ready m x t) :
    Ready m x (fun i => R67.Matrix.rebate (g i) (front i) (order (E i)) (P i) (t i)) :=
  let hs := (hg.invoice hp hf ht).bidFields.proj2.proj2.inter (hg.ordinaryData hp).labels
  hs.weighted (fun ⦃_ _ _⦄ _ _ h => h.rebate _) (CanCall.fixed _ _ _ (1:ℚ))
omit [(i : I) → DecidableEq (D i)] in
theorem earnings (hp : Ready m x P) (hf : CanCall m x front) :
    Ready m x (fun i => R67.Matrix.earnings (g i) (front i) (order (E i)) (P i)) :=
  (hg.ordinaryData hp).labels.weighted (fun ⦃_ _ _⦄ _ _ h => h.rebate _)
    (fun ⦃_ _ _⦄ r _ hs => ((hf.atValue hp).via r).share hs)
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem received (hp : Ready m x P) (hf : CanCall m x front) :
    Ready m x (fun i => R67.Matrix.received (g i) (front i) (P i)) := by
  have hm := hf.atValue hp
  apply (Ready.fixed m x R67.p).mul
  apply hm.papers.ids.setSum
  intro J j y r a ha _
  exact (hm.massAt r a ha).mul ((hg.via r).bill (hm.bidAt r a ha).bidFields.proj1)
end Given
end Tempo.Joint

/-! Control -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Pack R67.Orders R67.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}
open R67.Matrix
variable {A : ∀ i,Finset (Fin (M i).count)} {l : ∀ i,V i → Bit}
    {front : ∀ i,R67.Front (E i) (D i)}
    {rows : ∀ i,R67.Matrix.Rows (R67.Matrix.Id (E i) (D i))}

theorem Ready.moveId (E D : I → Type) [∀ i,QCode (E i)] [∀ i,QCode (D i)] [∀ i,Fintype (D i)]
    (ht : Ready m x t) : CanCall m x (fun i =>
      R67.Matrix.Id.child (E:=E i) (D:=D i) (t i)) :=
  fun ⦃_ _ _⦄ r _ h => (ht.via r).child h
namespace Given
variable (hg : Given m x g) (hp : Ready m x P) (hf : CanCall m x front)
include hg hp
omit [(i : I) → DecidableEq (D i)] in
theorem limits :
    Ready m x (fun i => R67.Matrix.limits (g i) (order (E i)) (P i)) := by
  have hh := hg.ordinaryData hp
  apply hh.labels.each
  intro J j y r a ha
  have ht := (ha.rebate (fun i => E (j i))).var
  have he := (Ready.fixed _ _ refundCap).mul ((hh.via r).exposure ha)
  exact ((Ready.literal _ y _ 0).line ht).cons (ht.line (he.constant _)).unit
include hf
omit [(i : I) → DecidableEq (D i)] in
theorem control :
    Ready m x (fun i => R67.Matrix.control (g i) (front i) (order (E i)) (P i)) := by
  let X := fun i => R67.Matrix.Id (E i) (D i)
  have hY := (hg.ordinaryData hp).volume
  have ht := hg.current
  have hz := (Ready.ceiling m x E D).var
  have hl := (Ready.fixed m x R67.k).times hz
  have h₁ := hz.line (hY.constant X)
  have hc := ((Ready.fixed m x (2*R67.u)).mul hY).constant X
  have hw := (Ready.fixed m x haltWeight).times ht
  have hm := (Ready.fixed m x (quoteSlack*R67.k)).mul hY
  have h₂ := ((hg.bill (hf.atValue hp).register.proj1).constant X).line
    (((hc.plus hw).plus hl).shift hm)
  have ha := (hl.shift (hg.received hp hf)).plus
    ((Ready.fixed m x (-R67.J)).times (hg.earnings hp hf))
  have hb := ((Ready.fixed m x (2*R67.u)).times
    (ht.shift hY.negate)).plus ((Ready.fixed m x compErr).times ht)
  exact h₁.cons (h₂.cons (ha.line hb).unit)

theorem gate (ht : Ready m x t) :
    Ready m x (fun i => R67.Matrix.gate (g i) (front i) (order (E i)) (P i) (t i)) := by
  apply Ready.append
  · apply hg.edges.each
    intro J j y r _ he
    have hu := he.edgeVar (fun i => D (j i))
    exact (((ht.via r).child hu).var.line hu.var).unit
  have hw := hg.current
  exact (((hw.rename (ht.moveId E D)).plus (hg.repayment hp hf ht)).line hw).unit
end Given
end Tempo.Joint

/-! Explicit -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Pack R67.Orders R67.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}
open R67.Matrix
variable {A : ∀ i,Finset (Fin (M i).count)} {l : ∀ i,V i → Bit}
    {front : ∀ i,R67.Front (E i) (D i)}
    {rows : ∀ i,R67.Matrix.Rows (R67.Matrix.Id (E i) (D i))}
variable {lp : ∀ i,R67.Matrix.Problem (E i) (D i)}
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.pairLP (hl : Ready m x lp) :
    Ready m x (fun i => ((lp i).minimize,(lp i).rows)) := hl
namespace Given
variable (hg : Given m x g)
include hg

theorem subtree (hf : CanCall m x front) (hp : Ready m x P) (n : ℕ) :
    Ready m x (fun i => R67.Matrix.subtree (g i) (front i) (order (E i)) n (P i)) := by
  induction n generalizing I with
  | zero => exact hg.supports hp
  | succ n ih =>
    simp only [R67.Matrix.subtree]
    apply (hg.supports hp).append
    apply ((hg.limits hp).append (hg.control hp hf)).append
    apply (Ready.fixed m x (univ:Finset Slot)).each
    intro J j y r t ht
    have h := hg.via r
    have he := hf.via r
    have hk := hp.via r
    have hv := ih h he (h.bookedSet hk he ht)
    exact (h.gate hk he ht).append
      (hv.renamed (ht.moveId (fun i => E (j i)) (fun i => D (j i))))

theorem system :
    Ready m x (fun i => R67.Matrix.system (g i)) :=
  hg.objective.zip (hg.root.append (hg.subtree hg.front hg.free R67.depth))
omit [(i : I) → DecidableEq (D i)] in
theorem initialRows :
    Ready m x (fun i => Solver.initialRows (g i)) :=
  hg.objective.zip (hg.root.append (hg.supports hg.free))

theorem linear :
    Ready m x (fun i => Solver.program (g i)) :=
  hg.possible.ite ((hg.guard hg.edges.serial).ite hg.initialRows hg.system) hg.initialRows
end Given
end Tempo.Joint

/-! LabelsOut -/
namespace Tempo.Joint
open QCode Finset R67 Linear Write
variable {I : Type} {n d : I → ℕ} {m : I → Scale} {x : I → Word}
    {s : ∀ i,Mask (Fin (d i))}
    {a : ∀ i,Tip (Fin (n i)) (Fin (d i))}
    {u : ∀ i,R67.Matrix.Id (Fin (n i)) (Fin (d i))}
    {r : ∀ i,R67.Matrix.Form (R67.Matrix.Id (Fin (n i)) (Fin (d i)))}
    {row : ∀ i,R67.Matrix.Line (R67.Matrix.Id (Fin (n i)) (Fin (d i)))}
    {problem : ∀ i,R67.Matrix.Problem (Fin (n i)) (Fin (d i))}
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
      ∀ a : ∀ t,A (j t),Ready (m ∘ j) y a → Ready (m ∘ j) y (fun i => f (j i) (a i))) :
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
end Tempo.Joint
