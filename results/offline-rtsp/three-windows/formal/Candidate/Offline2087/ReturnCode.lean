import Candidate.Offline2087.ReturnProof
import Candidate.Offline2087.IslandCode
namespace Offline2087.Recovery
open OnlineRTSP OnlineRTSP.Network Offer Color Channel Island Quota

open OnlineRTSP.Bit OnlineRTSP.Stack
structure Data {I : Type} (n : I → Nat) (s : I → Expr) (C V : I → Type)
    [∀ i, Codec (C i)] [∀ i, Codec (V i)] (r : ∀ i, Recovery (C i) (V i)) : Prop where
  pool : Pool n s (fun i => (r i).vs)
  time : AxisData n s C (fun i => (r i).axis)
  home : Calc n s (fun i => (r i).home)
  first : Apply n s (fun i => (r i).first)
  marks : Apply n s (fun i => (r i).marks)
  prior : Apply n s (fun i => (r i).prior)
  central : Apply n s (fun i => (r i).central)
  metric : Apply n s (fun i => fare (r i).d)

namespace Data
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {c : ∀ i, Axis (C i)} {x : ∀ i, C i} {z : ∀ i, V i} {t : I → Rat}
    {g f : ∀ i, Paint (C i) (V i)} {p : ∀ i, C i → List (V i)}
    {o : ∀ i, C i → V i} {d : ∀ i, Space (V i)}
    {l : ∀ i, List (Orbit.VisitAt (V i))} {u : ∀ i, List (V i)}
    {r : ∀ i, Recovery (C i) (V i)} {q : ∀ i, Fraction (C i) (V i)}
    {e : ∀ i, Edge (V i)} {b : I → Slot} {D : I → Rat} {B : I → Nat}

omit dc fc dv fv in
theorem pull (h : Data n s C V r) {J : Type} {y : J → Expr} (k : J → I)
    (ctx : Ready (fun j => n (k j)) y (fun j => s (k j))) :
    Data (fun j => n (k j)) y (fun j => C (k j)) (fun j => V (k j)) (fun j => r (k j)) :=
  ⟨h.pool.pull k ctx,h.time.pull k ctx,h.home.pull k ctx,h.first.pull k ctx,
    h.marks.pull k ctx,h.prior.pull k ctx,h.central.pull k ctx,h.metric.pull k ctx⟩

omit dc fc dv fv in
theorem project (h : Data n s C V r) (v : Calc n s z) :
    Calc n s (fun i => (r i).project (z i)) :=
  Calc.ifThen (h.central.atArg v).use v h.home

omit dc fc dv fv in
theorem arc (h : Data n s C V r) (v : Calc n s e) :
    Calc n s (fun i => (r i).arc (e i)) := (h.project v.fst).pair (h.project v.snd)

omit dc fc dv fv in
theorem cost (h : Data n s C V r) : Apply n s (fun i => (r i).cost) :=
  fun ⦃_ _⦄ k _ ctx v => (h.metric.pull k ctx).atArg ((h.pull k ctx).arc v)

theorem usable (h : Data n s C V r) (v : Calc n s z) (j : Calc n s x) :
    Ready n s (fun i => (r i).usable (x i) (z i)) := by
  have u := h.project v
  have k := h.time.rank j
  have w := Island.offered_code h.marks h.prior
  apply h.time.labels.data.any (fun i a => (r i).axis.live a &&
    (r i).axis.before (x i) a && decide ((r i).project (z i) ∈ (r i).offered a))
  intro y t ctx
  have d := h.time.pull Visit.i ctx
  have a := (d.live.atArg t).use.and ((k.pull Visit.i ctx).le (d.rank t))
  exact a.and ((u.pull Visit.i ctx).member ((w.pull Visit.i ctx).atArg t))

theorem charges (h : Data n s C V r) :
    Apply n s (fun i (x : C i × Edge (V i)) => (r i).fee x.1 x.2) := by
  intro J y k x ctx p
  have a := h.pull k ctx
  exact ((a.usable p.snd.snd p.fst).ite (ctx.const 0) (a.cost.atArg p.snd).use).calc

omit dv fv in
theorem supplied (h : Data n s C V r) : Supplied n s C V (fun i => (r i).sys) := by
  refine ⟨h.time.labels,h.pool,h.time.seed,h.home,h.home.singleton,?_,?_,?_⟩
  · intro J y k x ctx p
    have t := h.time.pull k ctx
    have m := (h.first.pull k ctx).atArg p.snd
    exact ((t.live.atArg p.fst).use.and ((t.rank m).le (t.rank p.fst))).calc
  · intro J y k x ctx _
    exact (ctx.const (0:Rat)).calc
  · intro J y k x ctx _
    exact (ctx.const (0:Rat)).calc

omit dv fv in
theorem labels (h : Data n s C V r) :
    Ready n s (fun i => (r i).axis.labels.map (r i).stage) := by
  apply Calc.use
  apply h.time.labels.data.map (fun i => (r i).stage)
  intro y p ctx
  have n := (h.time.pull Visit.i ctx).rank p
  exact (n.pair (n.const ((0:Nat),(0:Rat),(0:Rat)))).calc

omit dc fc dv fv in
theorem index (h : Data n s C V r) (v : Calc n s b) :
    Calc n s (fun i => (r i).origin (b i)) :=
  (h.time.labels.data.index (Channel.decode v).fst).getD h.time.seed

theorem source (h : Data n s C V r) (need : Apply n s
    (fun i (x : C i × V i) => (q i).Y x.1 x.2))
    (price : Apply n s (fun i (x : C i × Edge (V i)) => (q i).X x.1 x.2)) :
    Source n s V (fun i => (r i).net (q i)) := by
  refine ⟨h.pool,h.home.singleton,h.home,h.labels,?_,?_,?_⟩
  · intro J y k v ctx p
    have x := (need.pull k ctx).atArg (((h.pull k ctx).index p.fst).pair p.snd)
    exact x
  · intro J y k v ctx p
    have x := (price.pull k ctx).atArg (((h.pull k ctx).index p.fst).pair p.snd)
    exact x
  · intro J y k v ctx p
    have t := h.pull k ctx
    exact (t.usable p.snd (t.index p.fst)).calc

omit fc in
theorem solution (h : Data n s C V r) (ok : ∀ i, (r i).Valid) (T : I → Rat) (B : I → Nat)
    (f : ∀ i, (r i).sys.Directed (r i).fee (T i) (B i) (q i))
    (src : Source n s V (fun i => (r i).net (q i))) :
    Calc n s (fun i => (r i).solution (q i)) :=
  (src.best (fun i => (ok i).balanced (f i)) h.cost).fst.map
    (fun i e => (r i).arc (orient e))
    (fun x ctx => (h.pull Visit.i ctx).arc (orientation x))

theorem solve (h : Data n s C V r) (ok : ∀ i, (r i).Valid) (cap : Ready n s D)
    (bound : Ready n s B) (pos : ∀ i, 0<B i) :
    Calc n s (fun i => (r i).solve (D i) (B i)) := by
  have out := h.supplied.route h.charges cap bound
  let A := fun i (m : Option (Stored.Table (Key (C i) (V i)) Rat)) =>
    m.map (fun t => (r i).solution (System.fromPoint (Stored.lookup 0 t)))
  have z : Calc n s (fun i => A i none) := PT.const h.home.input .tip
  have v : Calc n s (fun i => A i ((r i).sys.routeAnswer (r i).fee (D i) (B i))) := by
    apply out.option A z
    intro J y k w e ctx data
    let u := fun j => System.fromPoint (Stored.lookup 0 (w j))
    have b (j) : (r (k j)).sys.Directed (r (k j)).fee (D (k j)) (B (k j)) (u j) := by
      have p := System.route_spec (r (k j)).fee (ok (k j)).input (pos (k j)) (D (k j))
      rw [System.route,e j] at p
      exact p
    have t := h.pull k ctx
    have get := data.table (ctx.const (0:Rat)).calc
    have p : Source (fun j => n (k j)) y (fun j => V (k j)) (fun j => (r (k j)).net (u j)) := by
      apply t.source (q:=u)
      · intro K y' a x ctx' m
        exact (get.pull a ctx').atArg (Supplied.Y m.fst m.snd)
      · intro K y' a x ctx' m
        exact (get.pull a ctx').atArg (Supplied.X m.fst m.snd)
    exact (t.solution (fun _ => ok _) _ _ b p).some
  exact v.same (fun i => by unfold Recovery.solve System.route A;rw [Option.map_map];rfl)
end Data
end Offline2087.Recovery
