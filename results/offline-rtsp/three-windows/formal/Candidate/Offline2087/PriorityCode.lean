import Candidate.Offline2087.BestResponse
namespace Offline2087.Priority
open OnlineRTSP OnlineRTSP.Network Color Channel Offer Quota Island

open OnlineRTSP.Stack OnlineRTSP.Bit
structure Supplied {I : Type} (n : I → Nat) (s : I → Expr) (V : I → Type)
    [∀ i, Codec (V i)] (q : ∀ i, Request (V i)) : Prop where
  points : Pool n s (fun i => (q i).vs)
  seed : Calc n s (fun i => (q i).seed)
  level : Apply n s (fun i => (q i).level)
  need : Apply n s (fun i => (q i).need)
  cost : Apply n s (fun i => (q i).c)
  valid : ∀ i, (q i).Valid

namespace Supplied
variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {q : ∀ i, Request (V i)} {e : ∀ i, Edge (V i)} {x : ∀ i, V i} {T : I → Rat}
    {z : ∀ i, Fraction (V i) (V i)} {k : I → Nat}
omit dv fv in
theorem pull (h : Supplied n s V q) {J : Type} {y : J → Expr} (k : J → I)
    (ctx : Ready (fun j => n (k j)) y (fun j => s (k j))) :
    Supplied (fun j => n (k j)) y (fun j => V (k j)) (fun j => q (k j)) :=
  ⟨h.points.pull k ctx,h.seed.pull k ctx,h.level.pull k ctx,h.need.pull k ctx,h.cost.pull k ctx,
    fun _ => h.valid _⟩

omit fv in
theorem clock (h : Supplied n s V q) : AxisData n s V (fun i => (q i).axis) := by
  have k := sort_code h.points.data (h:=fun i x => ((q i).level x:Rat))
    (fun ⦃_ _⦄ k _ c x => ((h.level.pull k c).atArg x).use.ofNat.calc)
  exact ⟨⟨k,fun i => (h.valid i).clock.full⟩,h.seed,
    fun ⦃_ _⦄ _ _ ctx _ => (ctx.const true).calc,fun ⦃_ _⦄ _ _ ctx _ => (ctx.const (0:Rat)).calc⟩

theorem hub (h : Supplied n s V q) : Calc n s (fun i => (q i).data.home) :=
  h.clock.place (h.seed.code.const 1)
omit fv in
theorem starts (h : Supplied n s V q) : Apply n s (fun i => (q i).start) := by
  intro J y k x c v
  have a := h.pull k c
  have p := (a.need.atArg v).use
  have t := a.clock.labels.data.find (fun i y => decide ((q (k i)).need (x i) ≤ (q (k i)).level y))
    (fun t ctx => (p.pull Visit.i ctx).le (((a.level.pull Visit.i ctx).atArg t).use))
  exact t.getD a.seed

theorem data (h : Supplied n s V q) :
    Recovery.Data n s V V (fun i => (q i).data) := by
  have empty : Calc n s (fun i => ([] : Graph (V i))) := PT.const h.seed.input .tip
  exact ⟨h.points,h.clock,h.hub,h.starts,fun ⦃_ _⦄ _ _ _ x => x.singleton,empty.constant,
    fun ⦃_ _⦄ _ _ ctx _ => (ctx.const true).calc,
    fun ⦃_ _⦄ _ _ ctx _ => (ctx.const (0:Rat)).calc⟩

theorem charged (h : Supplied n s V q) :
    Apply n s (fun i (a : V i × Edge (V i)) => (q i).charged (q i).c a.1 a.2) := by
  intro J y k v c t
  have a := h.pull k c
  exact ((a.data.usable t.snd.snd t.fst).ite (c.const 0) (a.cost.atArg t.snd).use).calc

omit dv fv in
theorem bound (h : Supplied n s V q) : Ready n s (fun i => (q i).maxCount) := by
  have a := h.points.data.length.add (h.seed.code.const 1)
  exact a.mul a

theorem run (h : Supplied n s V q) (b : Ready n s T) :
    Calc n s (fun i => (q i).run (q i).c (T i)) := by
  have r := h.data
  have out := r.supplied.route h.charged b h.bound
  let A := fun i (m : Option (Stored.Table (Key (V i) (V i)) Rat)) =>
    m.map (fun t => (q i).extract (q i).c (System.fromPoint (Stored.lookup 0 t)))
  have nilResult : Calc n s (fun i => A i Option.none) := PT.const h.seed.input .tip
  have result : Calc n s (fun i =>
      A i ((q i).data.sys.routeAnswer ((q i).charged (q i).c) (T i) (q i).maxCount)) := by
    apply out.option A nilResult
    intro J y k w e ctx data
    let u := fun j => System.fromPoint (Stored.lookup 0 (w j))
    have good (j) : ((q (k j)).data.net (u j)).Balanced := by
      have p := System.route_spec ((q (k j)).charged (q (k j)).c)
        (h.valid (k j)).data.input (q (k j)).room (T (k j))
      rw [System.route,e j] at p
      exact (h.valid _).balanced_at p
    have g := r.pull k ctx
    have get := data.table (ctx.const (0:Rat)).calc
    have a : Source (fun j => n (k j)) y (fun j => V (k j)) (fun j => (q (k j)).data.net (u j)) := by
      apply g.source (q:=u)
      · intro K y' v x ctx' m
        exact (get.pull v ctx').atArg (Color.Supplied.Y m.fst m.snd)
      · intro K y' v x ctx' m
        exact (get.pull v ctx').atArg (Color.Supplied.X m.fst m.snd)
    have t := a.best good (h.cost.pull k ctx)
    exact (t.fst.map (fun _ => orient) (fun v _ => orientation v)).some
  exact result.same (fun i => by unfold Request.run System.route A;rw [Option.map_map];rfl)

omit dv fv in
theorem unit (h : Supplied n s V q) : Ready n s (fun i => (q i).unit) :=
  h.points.graph.data.common h.cost

theorem top (h : Supplied n s V q) : Ready n s (fun i => (q i).costIn (q i).star) := by
  have k := h.hub
  have w := h.points.data.sumOn (f:=fun i x => (q i).c ((q i).axis.late,x))
    (fun ⦃_ _⦄ a _ ctx t => (h.cost.pull a ctx).atArg ((k.pull a ctx).pair t))
  apply ((h.unit.ofNat.ratMul w).floor.posPart).same
  intro i
  have e : Request.price (q i).c (q i).star =
      sumOn (q i).vs (fun x => (q i).c ((q i).axis.late,x)) := by
    rw [Request.price,Request.star,sum_map]
    apply sumOn_congr;intro x _
    exact Rat.add_zero _
  rw [Request.costIn,e]

theorem probe (h : Supplied n s V q) (p : Ready n s k) :
    Calc n s (fun i => (q i).probe (k i)) :=
  h.run (p.ofNat.ratDiv h.unit.ofNat)
theorem test (h : Supplied n s V q) : Apply n s (fun i => (q i).test) :=
  fun ⦃_ _⦄ k _ ctx u => ((h.pull k ctx).probe u.use).isSome.calc
theorem answer (h : Supplied n s V q) : Calc n s (fun i => (q i).answer) := by
  have k := h.top.binaryMin h.test
  have none : Calc n s (fun i => ([] : Graph (V i))) := PT.const h.seed.input .tip
  exact (h.probe k).getD none
end Supplied
end Offline2087.Priority
