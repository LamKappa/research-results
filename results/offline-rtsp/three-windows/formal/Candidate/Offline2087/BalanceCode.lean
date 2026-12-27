import Candidate.Offline2087.BalanceRows
namespace Offline2087.Color.Supplied
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Offline2087.Program
open scoped Offline2087.LP
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [c : ∀ i, Codec (C i)] [ec : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [v : ∀ i, Codec (V i)] [ev : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {a : ∀ i, System (C i) (V i)} {i : ∀ j, C j} {x : ∀ j, V j} {e : ∀ j, Edge (V j)}
    {F : ∀ i, Fraction (C i) (V i)} {d : ∀ i, Space (V i)}
    {w : ∀ i, C i → Edge (V i) → Rat} {B : I → Nat} {T : I → Rat}

theorem augmented (h : Supplied n s C V a) {P : ∀ j, List (LP.Row (Key (C j) (V j)))}
    (rows : Calc n s P) (k : Ready n s B) :
    Calc n s (fun j => LP.solveCuts (a j).vs (a j).keys (P j) (a j).cuts (yKey (a j).seed (a j).root) (B j)) := by
  letI : ∀ j, Indexed (Key (C j) (V j)) := fun j => ⟨(a j).keys,h.variables.full j⟩
  have p : Universe n s (fun j => Key (C j) (V j)) := h.variables
  have others : Calc n s (fun j => (a j).others) :=
    h.points.data.filter (fun j v => decide (v ∉ (a j).ports))
      (fun v c => (v.member (h.via.pull Visit.i c)).not.same (fun _ => by simp))
  have pairs : Calc n s (fun j => (a j).cuts) := by
    unfold System.cuts
    apply h.colors.data.flatMap
    intro z i u
    apply (others.pull Visit.i u).map
    intro y v t
    have q := i.pull Visit.i t
    have data := (h.pull Visit.i u).pull Visit.i t
    have keys := (p.pull Visit.i u).pull Visit.i t
    exact LP.store_demand keys v data.start (Y q v) (data.link q)
  exact LP.combined_program h.points p rows pairs (Y h.first h.start)
    k


omit ec fc ev fv in
theorem rate (h : Supplied n s C V a) (p : Calc n s i) {f : ∀ j, Edge (V j) → Rat}
    (v : Apply n s f) :
    Calc n s (fun j => (a j).rate (i j) (f j)) := by
  apply h.points.graph.data.map (fun j e => (xKey (i j) e,f j e))
  intro y e ctx
  exact (X (p.pull Visit.i ctx) e).pair ((v.pull Visit.i ctx).atArg e)

omit ec fc in
theorem priceTo (t : Calc n s x) :
    Apply n s (fun j => Split.priceTo (x j)) := by
  intro J y k e ctx b
  have v := t.pull k ctx
  have u := (b.snd.eq v).ite (ctx.const (1:Rat)) (ctx.const 0)
  have p := (b.fst.eq v).ite (ctx.const (1:Rat)) (ctx.const 0)
  exact (u.ratSub p).calc

omit ec fc in
theorem balances (h : Supplied n s C V a) (p : Calc n s i) (t : Calc n s x) :
    Calc n s (fun j => (a j).balances (i j) (x j)) := by
  have k := priceTo t
  have pos := h.rate p k
  have neg := h.rate p (f:=fun j e => (-1)*Split.priceTo (x j) e) (by
    intro J y f v ctx q
    exact ((ctx.const (-1:Rat)).ratMul ((k.pull f ctx).atArg q).use).calc)
  have z := (p.code.const (0:Rat)).calc
  exact (pos.pair z).cons (neg.pair z).singleton

theorem route (h : Supplied n s C V a)
    (cost : Apply n s (fun i (t : C i × Edge (V i)) => w i t.1 t.2))
    (cap : Ready n s T) (b : Ready n s B) :
    Calc n s (fun i => (a i).routeAnswer (w i) (T i) (B i)) := by
  have r := h.colors.data.flatMap (fun j i => (a j).rate i (w j i)) (by
    intro y i ctx
    apply (h.pull Visit.i ctx).rate i (f:=fun j => w j.i j.a)
    intro J z k e m p
    have t := ((cost.pull Visit.i ctx).pull k m).atArg ((i.pull k m).pair p)
    exact t)
  have extra := h.colors.data.flatMap (fun j i => (a j).vs.flatMap ((a j).balances i)) (by
    intro y i ctx
    have p := h.pull Visit.i ctx
    apply p.points.data.flatMap (fun j => (a j.i).balances j.a)
    intro z x m
    exact (p.pull Visit.i m).balances (i.pull Visit.i m) x)
  exact h.augmented (h.constraints.append ((r.pair cap.calc).cons extra)) b

end Offline2087.Color.Supplied
