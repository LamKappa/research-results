import Word3.Output
import Word3.Tape

/-! A uniform direct fallback for sizes below the fixed threshold.
It never reads any partially accumulated tables. RAM addresses 5–8
hold count, signed weight and the two one-based witnesses. -/
namespace Word3.Direct
open Ram

def tmp : Temp := ⟨12,40⟩

def imm (v : ℕ) : Term := .constant (v:ℤ)
def header (i : ℕ) : Term := .port (imm i)
def plus (a b : Term) := Term.op .add a b
def times (a b : Term) := Term.op .mul a b
def readPos (lane reg : ℕ) : Term :=
  .port (plus (plus (times (imm lane) (header 0)) (.reg reg)) (imm 4))

def diff := Term.op .sub (plus (readPos 0 3) (readPos 2 4)) (readPos 4 2)
def timesWeight := times (readPos 1 3) (readPos 3 4)

def all4 (a b c d : Code) := Code.seq a (.seq b (.seq c d))

def clear := all4 (tmp.assign 5 (imm 0)) (tmp.assign 6 (imm 0))
  (tmp.assign 7 (imm 0)) (tmp.assign 8 (imm 0))

def inc (i : ℕ) := plus (.reg i) (imm 1)

def hit := all4 (tmp.assign 5 (inc 5)) (tmp.assign 6 (plus (.reg 6) timesWeight))
  (tmp.assign 7 (inc 3)) (tmp.assign 8 (inc 4))

def check := tmp.whenZero diff hit .skip

def inner := tmp.down 4 (header 2) check
def middle := tmp.down 3 (header 1) inner

def resultSize := times (imm 4) (header 3)
def resultBase := plus resultSize (imm 64)

def atRow (j : ℕ) := plus resultBase (plus (times (imm 4) (.reg 2)) (imm j))
def report (j : ℕ) := tmp.store (atRow j) (.reg (5+j))
def flush := all4 (report 0) (report 1) (report 2) (report 3)

def oneTarget := Code.seq clear (.seq middle flush)
def scan := tmp.down 2 (header 3) oneTarget

def program := Code.seq scan
  (.seq (tmp.assign 0 resultSize) (tmp.assign 1 resultBase))
def code := Code.seq program Copy.output

def directWords (n : ℕ) := 70 + 8*n
def start (x : Instance) := 4*x.c + 64

def innerTime (nb : ℕ) := Temp.downTime (header 2) nb 1800
def middleTime (na nb : ℕ) := Temp.downTime (header 1) na (innerTime nb)
def oneTime (na nb : ℕ) := 4000 + middleTime na nb
def passTime (x : Instance) := Temp.downTime (header 3) x.c (oneTime x.a x.b)
def prepTime (x : Instance) := passTime x + 800
def steps (x : Instance) := prepTime x + (260+288*(4*x.c)) + 1

structure Wide (κ h n w : ℕ) : Prop where
  control : directWords n ≤ w
  values : 3*n^κ ≤ w
  weights : (n+2)^h ≤ w
  counts : n^2 ≤ w
  products : (n+2)^h*(n+2)^h ≤ w
  sums : n^2*((n+2)^h*(n+2)^h) ≤ w

abbrev box (x : Instance) (n w : ℕ) := device x n (directWords n) w

end Word3.Direct
