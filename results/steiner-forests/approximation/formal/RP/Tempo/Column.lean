import RP.Tempo.Toss
namespace Tempo.Linear
open R85
abbrev Tip (E D : Type) := E ⊕ E ⊕ (D × E) ⊕ Mask D ⊕ Bool
abbrev Column (E D : Type) := List Slot × Tip E D
variable {E D : Type}
def separate : R85.Matrix.Id E D → Column E D
  | .original e => ([],.inl e)
  | .edge e => ([],.inr (.inl e))
  | .flow d e => ([],.inr (.inr (.inl (d,e))))
  | .refund a => ([],.inr (.inr (.inr (.inl a))))
  | .top => ([],.inr (.inr (.inr (.inr false))))
  | .child t r => (t::(separate r).1,(separate r).2)

def decodeTip : Tip E D → R85.Matrix.Id E D
  | .inl e => .original e
  | .inr (.inl e) => .edge e
  | .inr (.inr (.inl (d,e))) => .flow d e
  | .inr (.inr (.inr (.inl a))) => .refund a
  | .inr (.inr (.inr (.inr _))) => .top

def read (v : Column E D) := v.1.foldr R85.Matrix.Id.child (decodeTip v.2)
theorem identify (r : R85.Matrix.Id E D) : read (separate r)=r := by
  induction r with
  | child t r ih => exact congrArg (R85.Matrix.Id.child t) ih
  | _ => rfl

end Tempo.Linear
namespace Tempo
open QCode Finset R85
variable {I : Type} {E D : I → Type}
    [∀ i,QCode (E i)] [∀ i,QCode (D i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {d : ∀ i,D i} {e : ∀ i,E i}
    {σ : ∀ i,Mask (D i)} {t : I → Slot}
    {r : ∀ i,R85.Matrix.Id (E i) (D i)}
    {f g : ∀ i,R85.Matrix.Form (R85.Matrix.Id (E i) (D i))}
    {l : ∀ i,R85.Matrix.Rows (R85.Matrix.Id (E i) (D i))}
    {c : I → ℚ}

open Linear

instance columnCode {E D : Type} [QCode E] [QCode D] [Fintype D] :
    QCode (R85.Matrix.Id E D) where
  word a := word (separate a)
  sep := by
    intro a b h
    have he := congrArg Linear.read (QCode.sep h)
    rwa [identify,identify] at he

instance formCode {X : Type} [QCode X] : QCode (R85.Matrix.Form X) where
  word a := word (a.base,a.terms)
  sep := by
    intro a b h
    have he := QCode.sep h
    cases a;cases b;simp_all

instance lineCode {X : Type} [QCode X] : QCode (R85.Matrix.Line X) where
  word a := word (a.left,a.right)
  sep := by
    intro a b h
    have he := QCode.sep h
    cases a;cases b;simp_all

instance problemCode {E D : Type} [QCode E] [QCode D] [Fintype D] :
    QCode (R85.Matrix.Problem E D) where
  word a := word (a.minimize,a.rows)
  sep := by
    intro a b h
    have he := QCode.sep h
    cases a;cases b;simp_all

theorem Ready.columnFields (hr : Ready m x r) :
    Ready m x (fun i => separate (r i)) := hr
theorem Ready.tip {p : ∀ i,Tip (E i) (D i)}
    (ht : Ready m x p) (he : ∀ i,separate (r i)=([],p i)) :
    Ready m x r :=
  show Ready m x (fun i => separate (r i)) from
    ((Ready.nil m x (fun _ => Slot)).zip ht).change fun i => (he i).symm

theorem Ready.original (D : I → Type) [∀ i,QCode (D i)] [∀ i,Fintype (D i)]
    (he : Ready m x e) :
    Ready m x (fun i => R85.Matrix.Id.original (D:=D i) (e i)) := by
  apply Ready.tip (p:=fun i => Sum.inl (e i))
  · exact he.left _
  intro i;rfl

theorem Ready.edgeVar (D : I → Type) [∀ i,QCode (D i)] [∀ i,Fintype (D i)]
    (he : Ready m x e) :
    Ready m x (fun i => R85.Matrix.Id.edge (D:=D i) (e i)) := by
  apply Ready.tip (p:=fun i => Sum.inr (.inl (e i)))
  · exact (he.left _).right _
  intro i;rfl

theorem Ready.flowVar (hd : Ready m x d) (he : Ready m x e) :
    Ready m x (fun i => R85.Matrix.Id.flow (d i) (e i)) := by
  apply Ready.tip (p:=fun i => Sum.inr (.inr (.inl (d i,e i))))
  · exact (((hd.zip he).left _).right _).right _
  intro i;rfl

theorem Ready.rebate (E : I → Type) [∀ i,QCode (E i)] (ha : Ready m x σ) :
    Ready m x (fun i => R85.Matrix.Id.refund (E:=E i) (σ i)) := by
  apply Ready.tip (p:=fun i => Sum.inr (.inr (.inr (.inl (σ i)))))
  · exact (((ha.left _).right _).right _).right _
  intro i;rfl

theorem Ready.ceiling (m : Scale) (x : I → Word) (E D : I → Type)
    [∀ i,QCode (E i)] [∀ i,QCode (D i)] [∀ i,Fintype (D i)] :
    Ready m x (fun i => R85.Matrix.Id.top (E:=E i) (D:=D i)) := by
  apply Ready.tip (p:=fun _ => Sum.inr (.inr (.inr (.inr false))))
  · exact ((((Ready.fixed m x false).right _).right _).right _).right _
  intro i;rfl

theorem Ready.child (ht : Ready m x t) (hr : Ready m x r) :
    Ready m x (fun i => R85.Matrix.Id.child (t i) (r i)) :=
  (ht.cons hr.columnFields.proj1).zip hr.columnFields.proj2

end Tempo
