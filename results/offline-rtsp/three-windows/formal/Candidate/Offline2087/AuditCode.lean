import Candidate.Offline2087.BaseCode
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Quota Island
open scoped Offline2087.Program
namespace Ctx
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    [ix : ∀ i, Program.Indexed (V i)]
    {f : ∀ i, Field (C i) (V i)} {S T : ∀ i, Side (V i)} {g h : ∀ i, Routes (C i) (V i)}
    {p : ∀ i, Post (C i) (V i)} {u : ∀ i, C i} {x : ∀ i, V i} {N : I → Nat}
    {R : ∀ i, List (Routes (C i) (V i))} {r : ∀ i, Book (C i) (V i)}
    {P : ∀ i, Query (C i) (V i)} {D : ∀ i, Methods (C i) (V i)}
    {k : ∀ i, StateKey (C i) (V i)} {l : ∀ i, List (Side (V i))}

omit dv fv ix in
theorem offered (ms : Calc n s p) (w : Calc n s g) (v : Calc n s u) :
    Calc n s (fun i => Island.offered (pins (p i)) (paint (g i)) (u i)) :=
  (select_code ms v).append (Program.vertices (select_code w v))

theorem avail (h : Ctx n s C V f) (ms : Calc n s p) (w : Calc n s g) (v : Calc n s x) :
    Ready n s (fun i => Blocks.avail (f i) (p i) (g i) (x i)) := by
  have b := h.rank (h.due.atArg v)
  apply h.colors.data.any (fun i j => decide (Blocks.rank (f i) ((f i).due (x i)) ≤ Blocks.rank (f i) j)
    && decide (x i∈Island.offered (pins (p i)) (paint (g i)) j))
  intro y j ctx
  have r := h.pull Visit.i ctx
  exact ((b.pull Visit.i ctx).le (r.rank j)).and ((v.pull Visit.i ctx).member
    (offered (ms.pull Visit.i ctx) (w.pull Visit.i ctx) j))

theorem fixed (h : Ctx n s C V f) (ms : Calc n s p) (w : Calc n s g) (v : Calc n s u) :
    Ready n s (fun i => Blocks.fixed (p i) (g i) (u i)) := by
  have a := select_code ms v
  have t := select_code w v
  apply every (Program.vertices t) (fun i y =>
    (pins (p i) (u i)).any (Island.side (paint (g i) (u i)) y))
  intro y b ctx
  have r := Island.side_code (h.points.pull Visit.i ctx) (t.pull Visit.i ctx) b
  exact (a.pull Visit.i ctx).any _ (fun q c => ((r.pull Visit.i c).atArg q).use)

theorem odds (h : Ctx n s C V f) (ms : Calc n s p) (w : Calc n s g) (v : Calc n s u) :
    Ready n s (fun i => Blocks.odds (f i) (p i) (g i) (u i)) := by
  have a := select_code ms v
  have t := select_code w v
  apply every h.points.data (fun i x => !Network.odd x (paint (g i) (u i)) ||
    decide (x ∈ pins (p i) (u i)))
  intro y b ctx
  exact ((t.pull Visit.i ctx).odd b).not.or (b.member (a.pull Visit.i ctx))

theorem examine (h : Ctx n s C V f) (sector : Calc n s S) (ms : Calc n s p) (w : Calc n s g) :
    Ready n s (fun i => Blocks.examine (f i) (S i) (p i) (g i)) := by
  have q := Program.unmask sector
  have m := every ms (fun i v => S i v.2)
    (fun p ctx => ((q.pull Visit.i ctx).atArg p.snd).use)
  have r := every w (fun i e => S i e.2.1 && S i e.2.2) (by
    intro y e ctx
    have u := q.pull Visit.i ctx
    exact (u.atArg e.snd.fst).use.and (u.atArg e.snd.snd).use)
  have b := every (h.land sector) (fun i => Blocks.avail (f i) (p i) (g i))
    (fun v c => (h.pull Visit.i c).avail (ms.pull Visit.i c) (w.pull Visit.i c) v)
  have c := every h.colors.data
    (fun i j => Blocks.fixed (p i) (g i) j && Blocks.odds (f i) (p i) (g i) j) (by
      intro y x ctx
      have t := h.pull Visit.i ctx
      have l := ms.pull Visit.i ctx
      have z := w.pull Visit.i ctx
      exact (t.fixed l z x).and (t.odds l z x))
  exact (m.and r).and (b.and c)

theorem view (h : Ctx n s C V f) (ms : Calc n s p) (w : Calc n s g) :
    Ready n s (fun i => profile (p i) (g i)) := by
  have odd := ms.map (fun i => symbol (g i)) (by
    intro y v ctx
    exact ((select_code (w.pull Visit.i ctx) v.fst).odd v.snd).calc)
  have edges := ms.map (fun i x => (p i).map (connection (g i) x)) (by
    intro y v ctx
    have d := Island.side_code (h.points.pull Visit.i ctx)
      (select_code (w.pull Visit.i ctx) v.fst) v.snd
    apply (ms.pull Visit.i ctx).map (fun j => connection (g j.i) j.a)
    intro z u c
    exact (d.pull Visit.i c).atArg u.snd)
  exact odd.use.pair edges.use

omit dv fv in
theorem suffix (h : Ctx n s C V f) (w : Calc n s g) (t : Calc n s u) :
    Ready n s (fun i => Blocks.suffix (f i) (g i) (u i)) := by
  apply w.sumOn (f:=fun i v => if Blocks.rank (f i) (u i)≤Blocks.rank (f i) v.1
    then fare (f i).d v.2 else 0)
  intro J y j q ctx v
  have p := h.pull j ctx
  have k := ((h.rank t).pull j ctx).le (p.rank v.fst)
  exact (k.ite (p.metric.atArg v.snd).use (k.const 0)).calc.same
    (fun _ => by simp only [decide_eq_true_eq])

omit dv fv in
theorem prices (h : Ctx n s C V f) (w : Calc n s g) :
    Ready n s (fun i => Blocks.prices (f i) (g i)) :=
  (h.colors.data.map (fun i j => (Blocks.suffix (f i) (g i) j).floor.toNat)
    (fun j c => ((h.pull Visit.i c).suffix (w.pull Visit.i c) j).floor.posPart.calc)).use

theorem matchKey (h : Ctx n s C V f) (z : Calc n s S) (b : Calc n s k) (w : Calc n s g) :
    Ready n s (fun i => Blocks.matchKey (f i) (S i) (k i) (g i)) :=
  ((h.examine z b.fst w).and ((h.view b.fst w).calc.eq b.snd.fst)).and
    ((h.prices w).calc.eq b.snd.snd)

end Ctx
end Offline2087.Blocks
