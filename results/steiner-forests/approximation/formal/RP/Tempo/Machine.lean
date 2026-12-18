import RP.Tempo.Ledger

/-! Explicit one-input language on finite words. All choices in an
execution are made by the program. "walk" reads a tagged list from right
to left, charging for both the parse and the environment at each step.
The only numerical instructions are exact rational register operations.
Their two tariffs are defined in Ledger. -/

namespace Tempo
def first (w : Word) := w.tail.take (w.headD 0).num.natAbs
def rest (w : Word) := w.tail.drop (w.headD 0).num.natAbs

@[simp] theorem first_pair (x y : Word) : first (pair x y) = x := by
  simp [first,pair,QCode.link]
@[simp] theorem rest_pair (x y : Word) : rest (pair x y) = y := by
  simp [rest,pair,QCode.link]

def flag (b : Prop) [Decidable b] : Word := if b then [1] else [0]

inductive Op
  | copy | literal (v : Word)
  | head | tail | firstField | nextField
  | size | empty | lex | cat
  | add | sub | mul | div | floor

def Op.effect : Op → Word → Word
  | .copy,w => w
  | .literal v,_ => v
  | .head,w => [w.headD 0]
  | .tail,w => w.tail
  | .firstField,w => first w
  | .nextField,w => rest w
  | .size,w => [w.length]
  | .empty,w => flag (w=[])
  | .lex,w => flag (first w ≤ rest w)
  | .cat,w => first w ++ rest w
  | .add,w => [(first w).headD 0 + (rest w).headD 0]
  | .sub,w => [(first w).headD 0 - (rest w).headD 0]
  | .mul,w => [(first w).headD 0 * (rest w).headD 0]
  | .div,w => [(first w).headD 0 / (rest w).headD 0]
  | .floor,w => [((w.headD 0).floor : ℚ)]

inductive Program
  | atom (op : Op)
  | seq (f g : Program)
  | fork (f g : Program)
  | branch (test yes no : Program)
  | walk (step : Program)

abbrev Result := Word × ℕ
def pay (m : Scale) (x : Word) (r : Result) : Result := (r.1,r.2 + m.fee x r.1)

def ask (env a b : Word) := pair env (pair a b)

def walkAux (m : Scale) (step : Word → Result) (env init : Word) : ℕ → Word → Result
  | 0,w => pay m (ask env init w) (init,0)
  | n+1,w =>
    if w=[] then pay m (ask env init w) (init,0)
    else
      let z := walkAux m step env init n (rest w)
      let r := step (ask env (first w) z.1)
      pay m (ask env init w) (r.1,r.2 + z.2)

def Program.run (m : Scale) : Program → Word → Result
  | .atom op,x => pay m x (op.effect x,0)
  | .seq f g,x =>
    let a := run m f x
    let b := run m g a.1
    pay m x (b.1,a.2 + b.2)
  | .fork f g,x =>
    let a := run m f x
    let b := run m g x
    pay m x (pair a.1 b.1,a.2+b.2)
  | .branch test yes no,x =>
    let a := run m test x
    let b := if a.1=[1] then run m yes x else run m no x
    pay m x (b.1,a.2+b.2)
  | .walk step,x =>
    let l := rest (rest x)
    pay m x (walkAux m (run m step) (first x) (first (rest x)) l.length l)

theorem Program.delivers (m : Scale) (p : Program) (x : Word) :
    m.size (p.run m x).1 ≤ (p.run m x).2 := by
  have h (z : Result) : m.size (pay m x z).1 ≤ (pay m x z).2 :=
    (m.output x z.1).trans (Nat.le_add_left _ _)
  cases p <;> rw [run] <;> exact h _

def Runs {I : Type} (m : Scale) (p : Program) (x y : I → Word) :=
  (∀ i, (p.run m (x i)).1=y i) ∧ Small (fun i => m.size (x i)) (fun i => (p.run m (x i)).2)

def Fast {I : Type} (m : Scale) (x y : I → Word) := ∃ p : Program,Runs m p x y

theorem Fast.spec {I : Type} {m : Scale} {x y : I → Word} (h : Fast m x y) :
    ∃ p : Program, ∃ e : ℕ, ∀ i, (p.run m (x i)).1=y i ∧
         (p.run m (x i)).2 ≤ (m.size (x i)+2)^e := by
  obtain ⟨p,hp,k,hk⟩ := h
  exact ⟨p,k,fun i => ⟨hp _,hk _⟩⟩

end Tempo
