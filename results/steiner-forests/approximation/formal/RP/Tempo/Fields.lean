import RP.Tempo.Explicit
import RP.SF85.Wire
namespace Tempo.Write
open R85 R85.Matrix Linear
variable {n d : ℕ}


abbrev Token := ℚ × ℚ
def numeral (n : ℕ) : Token := (0,n)
def rational (q : ℚ) : Token := (1,q)
def digit (a : Bool) : Token := (2,if a then 1 else 0)
def tag (a b c : Bool) := [digit a,digit b,digit c]
def put (q : Token) : List Bool :=
  if q.1=0 then Wire.nat q.2.num.natAbs
  else if q.1=1 then Wire.rat q.2 else [decide (q.2=1)]
def send (l : List Token) := l.flatMap put

def endKey : Tip (Fin n) (Fin d) → List Token
  | .inl e => tag false false false ++ [numeral e.val]
  | .inr (.inl e) => tag false false true ++ [numeral e.val]
  | .inr (.inr (.inl (i,e))) =>
    tag false true false ++ [numeral i.val,numeral e.val]
  | .inr (.inr (.inr (.inl s))) =>
    tag false true true ++ (Wire.word s).map digit
  | .inr (.inr (.inr (.inr _))) => tag true false false

def slot (t : Slot) := tag true false true ++ [numeral t.val]
def key (r : R85.Matrix.Id (Fin n) (Fin d)) :=
  (Linear.separate r).1.flatMap slot ++ endKey (Linear.separate r).2

def many {α : Type} (f : α → List Token) (l : List α) :=
  l.flatMap (fun x => digit true::f x) ++ [digit false]

def term (e : R85.Matrix.Id (Fin n) (Fin d) × ℚ) := key e.1 ++ [rational e.2]
def expr (f : R85.Matrix.Form (R85.Matrix.Id (Fin n) (Fin d))) :=
  rational f.base :: many term f.terms
def row (e : R85.Matrix.Line (R85.Matrix.Id (Fin n) (Fin d))) :=
  expr e.left ++ expr e.right
def table (p : Problem (Fin n) (Fin d)) := expr p.minimize ++ many row p.rows

@[simp] theorem number (n : ℕ) : put (numeral n)=Wire.nat n := by simp [numeral,put]
@[simp] theorem token (q : ℚ) : put (rational q)=Wire.rat q := by simp [rational,put]
@[simp] theorem bit (b : Bool) : put (digit b)=[b] := by cases b <;> norm_num [digit,put]
@[simp] theorem join (l r : List Token) : send (l++r)=send l++send r :=
  List.flatMap_append
@[simp] theorem cons (a : Token) (l : List Token) :
    send (a::l)=put a ++ send l := rfl
@[simp] theorem nil : send []=[] := rfl
theorem mask (l : List Bool) : send (l.map digit)=l := by
  induction l <;> simp [*]

theorem key_ok (r : R85.Matrix.Id (Fin n) (Fin d)) :
    send (key r)=Wire.key r := by
  induction r with
  | child t j ih =>
    have he : key (.child t j)=slot t ++ key j := by
      simp [key,Linear.separate,List.flatMap_cons]
    rw [he,join,ih];simp [slot,tag,Wire.key]
  | _ => simp [key,Linear.separate,endKey,tag,Wire.key,mask]

theorem repeated {α : Type} (f : α → List Token) (g : α → List Bool)
    (h : ∀ z,send (f z)=g z) (l : List α) :
    send (many f l)=Wire.many g l := by
  induction l with
  | nil => simp [many,Wire.many]
  | cons a l ih =>
    have he : many f (a::l)=digit true :: (f a ++ many f l) :=
      by simp [many]
    rw [he,cons,join,ih,h,bit,Wire.many];rfl

theorem term_ok (e : R85.Matrix.Id (Fin n) (Fin d) × ℚ) :
    send (term e)=Wire.term e := by simp [term,key_ok,Wire.term]
theorem expr_ok (e : R85.Matrix.Form (R85.Matrix.Id (Fin n) (Fin d))) :
    send (expr e)=Wire.expr e := by
  rw [expr,cons,token,repeated _ _ term_ok,Wire.expr]
theorem row_ok (e : R85.Matrix.Line (R85.Matrix.Id (Fin n) (Fin d))) :
    send (row e)=Wire.row e := by simp [row,expr_ok,Wire.row]
theorem exact (p : Problem (Fin n) (Fin d)) :
    send (table p)=Wire.table p := by rw [table,join,expr_ok,repeated _ _ row_ok,Wire.table]

end Tempo.Write
