import Candidate.Offline2087.RegionCode
namespace Offline2087.Blocks.Region
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Quota Island
open scoped Offline2087.Program

namespace Code
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    [ix : ∀ i, Program.Indexed (V i)]
    {f : ∀ i, Field (C i) (V i)} {S T : ∀ i, Side (V i)} {g h : ∀ i, Routes (C i) (V i)}
    {p : ∀ i, Post (C i) (V i)} {u : ∀ i, C i} {x : ∀ i, V i} {N : I → Nat}
    {R : ∀ i, List (Routes (C i) (V i))} {r : ∀ i, Book (C i) (V i)}
    {P : ∀ i, Query (C i) (V i)} {D : ∀ i, Methods (C i) (V i)}
    {k : ∀ i, StateKey (C i) (V i)} {l : ∀ i, List (Side (V i))}
    {b : ∀ i, Region (C i) (V i)} {v : ∀ i, V i} {q : ∀ i, Post (C i) (V i)}
    {money : I → List Nat} {w : ∀ i, Paint (C i) (V i)} {B : I → Nat}
    {j : ∀ i, C i} {m : ∀ i, Graph (V i)}

theorem weight (h : Code n s C V b) (l : Ready n s money) :
    Apply n s (fun i => (b i).weight (money i)) := by
  intro J y k v ctx q
  have w := (l.calc.pull k ctx).index ((h.ctx.pull k ctx).rank q)
  have x := (w.getD (ctx.const (0:Nat)).calc).use.ofNat
  exact (((h.live.pull k ctx).atArg q).use.ite x (x.const 0)).calc

theorem volume (h : Code n s C V b) (l : Ready n s money) :
    Ready n s (fun i => (b i).volume (money i)) :=
  h.ctx.colors.data.sumOn (h.weight l)

theorem scale (h : Code n s C V b) (l : Ready n s money) :
    Ready n s (fun i => (b i).scale (money i)) := (h.volume l).ratInv

omit dc fc in
theorem distance (h : Code n s C V b) {a : I → Rat} (u : Ready n s a)
    (nonneg : ∀ i, 0≤a i) :
    Apply n s (fun i => fare (pullMetric (b i).f.d (b i).project (a i) (nonneg i))) := by
  intro J y k e ctx q
  have v := h.pull k ctx
  have t := v.ctx.metric.atArg ((v.project q.fst).pair (v.project q.snd))
  exact (t.use.ratMul (u.pull k ctx)).calc

theorem normalized (h : Code n s C V b) (l : Ready n s money) :
    Apply n s (fun i => fare ((b i).normalized (money i))) :=
  h.distance (h.scale l) (fun _ => Region.scale_ok ..)

theorem eligible (h : Code n s C V b) :
    Apply n s (fun i (t : C i × V i) => (b i).allowed t.1 t.2) := by
  intro J y k v ctx t
  have u := h.pull k ctx
  exact ((u.live.atArg t.fst).use.and
    ((u.ctx.rank (u.first.atArg t.snd)).le (u.ctx.rank t.fst))).calc

theorem budget (h : Code n s C V b) (l : Ready n s money) :
    Apply n s (fun i => ((b i).bank (money i)).budget) := by
  intro J y k v ctx t
  have c := (h.weight l).pull k ctx
  exact ((c.atArg t).use.ratMul ((h.scale l).pull k ctx)).calc

theorem input (h : Code n s C V b) (l : Ready n s money) :
    InputTown n s C V (fun i => (b i).town (money i)) :=
  ⟨⟨h.ctx.colors,h.ctx.points,h.origin,h.center,h.portals.append h.shadows,
    h.eligible,h.normalized l,h.budget l⟩,h.marks,h.anchor,h.first,h.normalized l,
    h.radius.ratMul (h.scale l),h.tree⟩

theorem attach (h : Code n s C V b) (t : Calc n s q) :
    Apply n s (fun i => (b i).attach (q i)) := by
  intro J y k v ctx r
  have a := h.pull k ctx
  have p := Ports.program a.ctx.points a.spine (select_code (t.pull k ctx) r)
  exact Calc.ifThen (a.live.atArg r).use p (PT.const r.input .tip)

omit dc fc in
theorem projectG (h : Code n s C V b) (t : Calc n s m) :
    Calc n s (fun i => mapGraph (b i).project (m i)) := by
  apply t.map (fun i => mapEdge (b i).project)
  intro y e ctx
  have v := h.pull Visit.i ctx
  exact (v.project e.fst).pair (v.project e.snd)

omit dc fc in
theorem projectR (h : Code n s C V b) (t : Apply n s w) :
    Apply n s (fun i => mapRide (b i).project (w i)) :=
  fun ⦃_ _⦄ k _ ctx v => (h.pull k ctx).projectG ((t.pull k ctx).atArg v)

theorem finish (h : Code n s C V b) (t : Calc n s q) (m : Apply n s w) :
    Calc n s (fun i => (b i).finish (q i) (w i)) := by
  have joined := AxisData.append (h.attach t) m
  apply h.ctx.colors.data.flatMap (fun i c =>
    ((b i).attach (q i) c++w i c).map (Prod.mk c))
  intro y c ctx
  have g := (joined.pull Visit.i ctx).atArg c
  exact g.map (fun j => Prod.mk j.a) (fun t a => (c.pull Visit.i a).pair t)

theorem coarse (h : Code n s C V b) : Apply n s (fun i => (b i).doubled) := by
  have r := h.late
  have m : Apply n s (fun i => fare (b i).metric) :=
    h.distance (h.pin.code.const 1) (fun _ => by decide)
  have g := h.ctx.points.spanning h.ctx.points.data (h.anchor.atArg r) m
  have empty : Calc n s (fun i => ([] : Graph (V i))) := PT.const h.pin.input .tip
  intro J y k v ctx t
  have q := g.pull k ctx
  exact (Calc.ifThen ((r.pull k ctx).eq t) (q.append q) (empty.pull k ctx)).same
    (fun _ => by simp only [Region.doubled,decide_eq_true_eq];rfl)
end Code
end Offline2087.Blocks.Region
