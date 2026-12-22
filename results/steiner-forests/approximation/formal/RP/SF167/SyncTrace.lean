import RP.Tempo.Five
import RP.Tempo.Domain
/-! Actual evaluation paths in an arithmetic comparison model.
Variable-length headers are only used on correctly delimited pairs or
on the empty list. The only inputs to scalar arithmetic are rationals.
No branch evaluated in this relation can query a floor. -/
namespace Tempo.Joint
open QCode

def Delimited (x : Word) := x=[] ∨ ∃ a b,x=pair a b

theorem tagged (x y : Word) : Delimited (pair x y) := Or.inr ⟨x,y,rfl⟩
theorem list_tag {α : Type} [QCode α] (l : List α) : Delimited (word l) := by
  cases l
  · exact Or.inl rfl
  exact tagged ..

def Eligible : Op → Word → Prop
  | .copy,_ | .literal _,_ | .head,_ | .tail,_ | .size,_ | .empty,_ => True
  | .floor,_ => False
  | _,w => Delimited w

abbrev Record := List (Word × Word)

inductive Trace : Program → Word → Word → Record → Prop where
  | op {a : Op} {x} : Eligible a x → Trace (.atom a) x (a.effect x) [(x,a.effect x)]
  | seq {p q x y z u v} : Trace p x y u → Trace q y z v →
      Trace (.seq p q) x z ((x,z)::(u++v))
  | fork {p q x y z u v} : Trace p x y u → Trace q x z v →
      Trace (.fork p q) x (pair y z) ((x,pair y z)::(u++v))
  | yes {p q t x z u v} : Trace t x [1] u → Trace p x z v →
      Trace (.branch t p q) x z ((x,z)::(u++v))
  | no {p q t x z u v} : Trace t x [0] u → Trace q x z v →
      Trace (.branch t p q) x z ((x,z)::(u++v))
  | nil {p env b} : Trace (.walk p) (ask env b []) b [(ask env b [],b)]
  | more {p env b l a y z u v} : Trace (.walk p) (ask env b l) y u →
      Trace p (ask env a y) z v →
      Trace (.walk p) (ask env b (pair a l)) z ((ask env b (pair a l),z)::(u++v))

def Plain (p : Program) (x y : Word) := ∃ t,Trace p x y t

namespace Plain
variable {p q c : Program} {x y z : Word}

theorem op {a : Op} (he : Eligible a x) (h : a.effect x=y) : Plain (.atom a) x y :=
  h ▸ ⟨_,Trace.op he⟩
theorem seq (h : Plain p x y) (e : Plain q y z) : Plain (.seq p q) x z :=
  let ⟨_,a⟩ := h
  let ⟨_,b⟩ := e
  ⟨_,a.seq b⟩
theorem fork (h : Plain p x y) (e : Plain q x z) : Plain (.fork p q) x (pair y z) :=
  let ⟨_,a⟩ := h
  let ⟨_,b⟩ := e
  ⟨_,a.fork b⟩
theorem yes (h : Plain c x [1]) (e : Plain p x z) (q : Program) :
    Plain (.branch c p q) x z :=
  let ⟨_,a⟩ := h
  let ⟨_,b⟩ := e
  ⟨_,a.yes b⟩
theorem no (h : Plain c x [0]) (e : Plain q x z) (p : Program) :
    Plain (.branch c p q) x z :=
  let ⟨_,a⟩ := h
  let ⟨_,b⟩ := e
  ⟨_,a.no b⟩

theorem fold {α β : Type} [QCode α] [QCode β] (l : List α) (b : β)
    (f : α → β → β) (x : Word)
    (h : ∀ a t,a::t <:+ l → Plain p (ask x (word a) (word (t.foldr f b)))
      (word (f a (t.foldr f b)))) :
    Plain (.walk p) (ask x (word b) (word l)) (word (l.foldr f b)) := by
  induction l with
  | nil => exact ⟨_,Trace.nil⟩
  | cons a l ih =>
    obtain ⟨_,hs⟩ := ih fun u t e => h u t (e.trans (List.suffix_cons ..))
    obtain ⟨_,ht⟩ := h a l (List.suffix_refl _)
    exact ⟨_,hs.more ht⟩

end Plain
end Tempo.Joint
