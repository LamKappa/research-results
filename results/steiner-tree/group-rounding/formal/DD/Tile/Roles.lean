import DD.Tile.Data

/-! Discrete geometry of §§7–8. At a unary fork we keep both the row for
the ordinary orientation and every applicable equal-length allowance. No
hypothesis that the two children have a specified delay category is made. -/
namespace DD.Tile

inductive Kind
| T | C | N | Z
deriving Inhabited,DecidableEq,Repr

namespace Kind
def inner : List Kind := [C,N,Z]
def all : List Kind := [T,C,N,Z]
def plain (i : Kind) : Bool := i == N || i == Z
def last (i : Kind) : ℕ := if i == N then 18 else 32
def code (i : Kind) (k : ℕ) := if i == Z then 22+k else k
def level (i : Kind) : ℚ := if i == T || i == Z then 0 else cd
def upper (i : Kind) : ℚ := if i == T then cs else if i == Z then cd3 else 64/1000
end Kind

structure Role where
  i : Kind
  j : Kind
  ty : Kind
  slot : ℕ
deriving Repr,DecidableEq,Inhabited

namespace Role
open Kind
def unary (a : Role) := a.i == T
def wide (a : Role) := a.slot == 8 || a.slot == 9
def mid (a : Role) := a.slot == 12 || a.slot == 13
def spare (a : Role) := a.slot == a.ty.last || a.slot == a.ty.last+1
def shut (a : Role) : Bool := decide (a.slot ≥ a.ty.last+2)
def delay (a : Role) := a.wide || a.mid || a.spare
def half (a : Role) := a.slot == 6 || a.slot == 7 || a.delay || a.shut
def banded (a : Role) : Bool := (14 ≤ a.slot) && (a.slot < a.ty.last)
def hi (a : Role) := a.ty == N && a.banded
def lo (a : Role) := a.ty == Z && a.banded
def relay (a : Role) := a.slot == 4 || a.slot == 5 || a.half || a.lo
def need (a : Role) := a.slot != 0 && a.slot != 2
def allow (a : Role) := a.unary || !a.delay
def age (a : Role) : ℕ := if a.relay then if a.half then 1 else 2 else 0
def digit (a : Role) := (a.slot-14)%6
def quota (a : Role) := if a.lo then (a.slot-14)/6 else 0
def panel (a : Role) := if a.lo then a.digit else 6
def key (a : Role) := a.ty.code a.slot
def share (a : Role) : ℚ := if a.half then 1/2 else 1
def adjacent (a : Role) := (a.i == C) != (a.j == C)
def dual (a : Role) := a.relay && !a.half && a.i.plain && a.j.plain
def odd (a : Role) := a.slot % 2 == 1
def fullCost (a : Role) : Bool :=
  a.slot == 2 || a.slot == 3 || a.slot == 5 || a.slot == 7 || (a.shut && a.odd)
def factor (a : Role) : ℚ := if a.fullCost then 1 else if a.delay && a.odd then 2/5 else 0
def rate (a : Role) : ℚ :=
  if !a.need then 0 else if a.hi then ce else if a.lo then cd+ce*a.quota/2 else cD*a.share
def third (a : Role) := a.slot == 10 || a.slot == 11
def pays (a : Role) := a.slot == 11
def unaries (a : Role) : ℕ := if a.j == Z then 6 else if a.j == N && a.ty == N then 4 else 1
def coord (a : Role) : ℕ := if a.dual then 3 else 2

def next (a : Role) (pick : ℕ) : ℕ :=
  if a.j == Z then 14+6*a.age+pick else if a.ty == N then 14+pick else 4

def nearC (a : Role) (route : ℕ) :=
  (route == 0 && a.i == C) || (route == 1 && a.j == C)
def handler (a : Role) (route : ℕ) := a.adjacent && a.lo && a.nearC route

def types (i j : Kind) := if i == Z || j == Z then [Z] else [N,Z]

theorem panel_good (a : Role) : a.panel ≤ 6 := by unfold panel digit; split <;> omega
end Role

structure Job extends Role where
  way : ℕ
  special : Bool := false
  left : ℕ := 0
  right : ℕ := 0
deriving Repr,DecidableEq,Inhabited

namespace Job
open Kind

def split (a : Job) := a.way == 2
def typed (a : Job) := a.split && a.lo
def newTurn (a : Job) := a.typed && (a.left < 3) && (a.right < 3)
def child (a : Job) := a.j.code (a.toRole.next a.way)
def subpanel (a : Job) : ℕ := if a.j == Z then a.way else 6

def directions (a : Role) (d : ℕ) : List Job :=
  if d == 2 && a.lo then (List.range 4).flatMap fun l =>
    (List.range 4).map fun r => ⟨a,d,false,l,r⟩
  else if a.handler d then [⟨a,d,false,0,0⟩,⟨a,d,true,0,0⟩]
  else [⟨a,d,false,0,0⟩]

def list (a : Role) : List Job :=
  if !a.allow then [] else
  if a.unary then (List.range a.unaries).map fun d => ⟨a,d,false,0,0⟩
  else (List.range a.coord).flatMap (directions a)

def pool : List Job :=
  Kind.all.flatMap fun i => Kind.inner.flatMap fun j =>
  (Role.types i j).flatMap fun ty => (List.range (ty.last+4)).flatMap fun k =>
    list ⟨i,j,ty,k⟩

structure Label where
  off : ℕ
  onState : ℕ
  ratio : ℕ
  gain : ℚ

def badge (a : Job) (r : Bool) : Label :=
  let t := if r then a.j else a.i
  let kind := if r then a.right else a.left
  if a.typed then
    let num := if kind == 0 then 8 else if kind == 1 then 12 else if kind == 2 then t.last else t.last+2
    ⟨t.code num,t.code (num+1),10,if kind == 3 then 1 else 2/5⟩
  else
    let chosen := a.split || a.way == (if r then 1 else 0)
    let pass := chosen && a.relay
    let tag := if pass then (if a.split || a.half then 6 else 4)
               else if (chosen && a.need) || a.nearC a.way then 1 else 0
    let n := if a.special then 10 else tag
    let m := if a.special then 11 else if tag ≥ 4 then tag+1 else tag+2
    ⟨t.code n,t.code m,if tag ≥ 4 then 10 else 2,1⟩

def loEdge : ℕ → ℚ
  | 0 => 0
  | 1 => 1/4
  | 2 => 1/2
  | 3 => 4/5
  | _ => 1
end Job
end DD.Tile
