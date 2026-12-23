import Candidate.SmallCase
import Candidate.PermittedDeck
namespace OnlineRTSP.Bit
open Stack Deterministic
variable {I J A : Type} {N : I→Nat} {s : I→Expr} {z : I→Record16} {p : I→Cash}
    {c : I→Halves} {clock : I→Rat} {a : I→Test} {loc : I→Point} {q : Index} {flag : I→Bool}

structure Board (N : I→Nat) (s : I→Expr) (z : I→Record16) : Prop where
  origin : Ready N s (fun i => (z i).origin)
  x : Ready N s (fun i => (z i).x)
  R : Ready N s (fun i => (z i).R)
  F : Ready N s (fun i => (z i).F)
  V : Ready N s (fun i => (z i).V)
  sigma : Ready N s (fun i => (z i).sigma)
  y : Ready N s (fun i => (z i).y)
  remain : Values N s (fun i => (z i).remain)
  reserve : Ready N s (fun i => (z i).reserve)
  masses : Values N s (fun i => (z i).masses)

structure Pocket (N : I→Nat) (s : I→Expr) (p : I→Cash) : Prop where
  old : Values N s (fun i => (p i).old)
  fresh : Values N s (fun i => (p i).live)
  held : Values N s (fun i => (p i).reserve)

structure Children (N : I→Nat) (s : I→Expr) (c : I→Halves) : Prop where
  length : ∀ j b,Ready N s (fun i => (c i).length j b)
  loss : ∀ j b,Ready N s (fun i => (c i).loss j b)

theorem Values.total (a : Values N s loc) : Ready N s (fun i => Deterministic.total (loc i)) :=
  (((a 0).ratAdd (a 1)).ratAdd (a 2)).ratAdd (a 3)

theorem Values.marked (a : Values N s loc) (sel : Index→Bool) :
    Values N s (fun i k => if sel k then loc i k else 0) :=
  fun k => ((a k).const (sel k)).ite (a k) ((a k).const 0)

theorem Board.subset (a : Board N s z) (sel : Index→Bool) :
    Ready N s (fun i => onLength sel (z i)) := (a.remain.marked sel).total

theorem Board.scalar (a : Board N s z) (t : Point) :
    Ready N s (fun i => dot t (z i).remain) :=
  Values.total (loc:=fun i k => t k*(z i).remain k)
    (fun k => (a.R.const _).ratMul (a.remain k))

theorem Board.install (a : Board N s z) (b : Pocket N s p) (k : Index) (q : Rat) :
    Ready N s (fun i => installed (z i) (p i) k q) := by
  have fee := ((a.masses k).ratDiv (a.R.const 2)).ratAdd (b.old k)
  have ext := ((((a.R.const (3/2:Rat)).ratMul (a.masses k)).ratSub (a.remain k)).ratAdd (b.held k))
  exact ((a.R.const q).ratMul fee).ratAdd ((a.R.const (1-q)).ratMul ext)

theorem Board.bulkAmount (a : Board N s z) (b : Pocket N s p) (forest : Bool) (s0 : Point) :
    Ready N s (fun i => bulkCharge (z i) (p i) forest s0) := by
  apply Values.total
  intro k
  exact (a.R.const (forest && decide (0<s0 k ∧ s0 k<1))).ite (a.install b k (s0 k))
    ((a.R.const (capRate (s0 k))).ratMul (b.old k))

theorem Pocket.heard (a : Pocket N s p) (o : List Nat) (k : Option Index) :
    Ready N s (fun i => readStop o (p i) k) := by
  cases k with
  | none => exact (a.old 0).const 0
  | some k => exact (a.fresh.marked (fun j => (Deterministic.heard k.val o).contains j.val)).total

end OnlineRTSP.Bit

