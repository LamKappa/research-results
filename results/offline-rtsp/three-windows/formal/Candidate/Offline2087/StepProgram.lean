import Candidate.Offline2087.MaskProgram

namespace Offline2087.Program
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Growth Quota

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    [cvx : ∀ i, Indexed (V i)]
    {l : ∀ i, List (V i)} {g : ∀ i, Graph (V i)}
    {C : ∀ i, Side (V i)} {e : ∀ i, Edge (V i)} {p : ∀ i, V i → Rat}
    {z : ∀ i, List (Lot (V i))} {cs : ∀ i, Parts (V i)}

theorem region (pool : Calc n s l) (cost : Apply n s p) (x : Calc n s C) :
    Ready n s (fun i => Quota.region (l i) (p i) (C i)) := by
  apply pool.sumOn (f:=fun i v => if C i v then p i v else 0)
  intro J y k v ctx val
  have u := (unmask x k v ctx val).use
  exact (u.ite (cost k v ctx val).use (u.const 0)).calc

theorem debt (pool : Calc n s l) (lots : Calc n s z) (x : Calc n s C) :
    Ready n s (fun i => Quota.debt (l i) (z i) (C i)) := by
  apply lots.sumOn (f:=fun i t => if Quota.inside (l i) t.side (C i) then t.amount else 0)
  intro J y k u ctx val
  have t := lot val
  have h := inside (pool.pull k ctx) t.fst (x.pull k ctx)
  exact (h.ite t.snd.use (h.const 0)).calc

theorem load (lots : Calc n s z) (x : Calc n s e) :
    Ready n s (fun i => Quota.load (z i) (e i)) := by
  apply lots.sumOn (f:=fun i => useOn (e i))
  intro J y k u ctx val
  have t := lot val
  have h := crosses t.fst (x.pull k ctx)
  exact (h.ite t.snd.use (h.const 0)).calc

theorem speed (v : Calc n s cs) (x : Calc n s e) :
    Ready n s (fun i => Growth.speed (cs i) (e i)) := by
  apply v.sumOn (f:=fun i C => Quota.bit (Payment.crosses C (e i)))
  intro J y k u ctx val
  exact (bitOne (crosses val (x.pull k ctx))).calc

structure Fixed (n : I → Nat) (s : I → Expr) (V : I → Type)
    [∀ i, Codec (V i)] [∀ i, Indexed (V i)] (a : ∀ i, Instance (V i)) : Prop where
  pool : Universe n s V
  vertices : Calc n s (fun i => (a i).vs)
  home : Calc n s (fun i => (a i).root)
  reward : Apply n s (fun i => (a i).p)
  prices : Apply n s (fun i => (a i).c)
  atTime : Ready n s (fun i => (a i).lam)

namespace Fixed
variable {a : ∀ i, Instance (V i)} {t : ∀ i, Growth.State (V i)}

omit dv fv in
theorem pull (h : Fixed n s V a) {J : Type} {y : J → Expr} (k : J → I)
    (ctx : Ready (fun j => n (k j)) y (fun j => s (k j))) :
    Fixed (fun j => n (k j)) y (fun j => V (k j)) (fun j => a (k j)) :=
  ⟨h.pool.pull k ctx,h.vertices.pull k ctx,h.home.pull k ctx,h.reward.pull k ctx,
    h.prices.pull k ctx,h.atTime.pull k ctx⟩

theorem bank (h : Fixed n s V a) (u : Calc n s t) (x : Calc n s C) :
    Ready n s (fun i => (a i).bank (t i) (C i)) :=
  (h.atTime.ratMul (region h.vertices h.reward x)).ratSub
    (debt h.vertices (fields u).snd.snd.fst x)

theorem burn (h : Fixed n s V a) (u : Calc n s t) :
    Apply n s (fun i => (a i).burning (t i)) := by
  intro J y k x ctx b
  have d := h.pull k ctx
  have bank := d.bank (u.pull k ctx) b
  exact (((unmask b).atArg d.home).use.or ((bank.const 0).ratLt bank)).calc

theorem active (h : Fixed n s V a) (u : Calc n s t) :
    Calc n s (fun i => (a i).active (t i)) := (fields u).fst.masked (h.burn u)

theorem inactive (h : Fixed n s V a) (u : Calc n s t) :
    Calc n s (fun i => (a i).inactive (t i)) :=
  by
    have k : Apply n s (fun i C => !((a i).burning (t i) C)) :=
      fun ⦃J y⦄ p v ctx m => (h.burn u p v ctx m).use.not.calc
    exact (fields u).fst.masked k

theorem links (h : Fixed n s V a) (u : Calc n s t) :
    Calc n s (fun i => (a i).links (t i)) := by
  have on := h.active u
  have elig := h.vertices.graph.filter (fun i e => decide (0<(a i).rate (t i) e)) (by
    intro y edge ctx
    have k := speed (on.pull Visit.i ctx) edge
    exact (k.const 0).ratLt k)
  apply elig.map (fun i e => (some e,(a i).delay (t i) e))
  intro y edge ctx
  have rate := speed (on.pull Visit.i ctx) edge
  have paid := load ((fields u).snd.snd.fst.pull Visit.i ctx) edge
  have price := (h.prices.pull Visit.i ctx).atArg edge
  exact edge.some.pair ((price.use.ratSub paid).ratDiv rate).calc

theorem stops (h : Fixed n s V a) (u : Calc n s t) :
    Calc n s (fun i => (a i).stops (t i)) := by
  have set := (h.active u).filter (fun i C => !(C (a i).root))
    (fun C ctx => ((unmask C).atArg (h.home.pull Visit.i ctx)).use.not)
  apply set.map (fun i C => ((none : Option (Edge (V i))),(a i).bank (t i) C))
  intro y C ctx
  have x := (h.pull Visit.i ctx).bank (u.pull Visit.i ctx) C
  exact Calc.pair (PT.const x.input .tip) x.calc

theorem winner (h : Fixed n s V a) (u : Calc n s t) :
    Calc n s (fun i => (a i).winner (t i)) := by
  have e := (h.links u).append (h.stops u)
  apply e.listCases (fun _ => Instance.choose)
  · exact Calc.pair (PT.const e.input .tip) (e.code.const (0:Rat)).calc
  · intro J z k x vs _ ctx next rest
    exact rest.cheapest next (c:=fun _ p => p.2) (fun ⦃_ _⦄ _ _ _ q => q.snd)

theorem advance (h : Fixed n s V a) (u : Calc n s t) :
    Calc n s (fun i => (a i).step (t i)) := by
  have w := h.winner u
  have v := fields u
  have buys := v.snd.fst
  have first := v.fst
  have new : Calc n s (fun i => ((a i).piece (t i)).lots) :=
    (h.active u).map (fun i C => Lot.mk C ((a i).dt (t i)))
      (fun C ctx => C.pair (w.snd.pull Visit.i ctx))
  have values := new.append v.snd.snd.fst
  have retired := (h.inactive u).append v.snd.snd.snd
  let update (i : I) (e : Option (Edge (V i))) : Parts (V i) × Graph (V i) :=
    match e with
    | none => ((t i).groups,(t i).bought)
    | some x => (fuse (t i).groups x,x::(t i).bought)
  have k : Calc n s (fun i => update i ((a i).winner (t i)).1) := by
    apply w.fst.option update (first.pair buys)
    intro J y p x _ ctx edge
    exact (fused (h.pool.pull p ctx) (first.pull p ctx) edge).pair (edge.cons (buys.pull p ctx))
  apply PT.same (k.fst.pair (k.snd.pair (values.pair retired)))
  intro i
  change encode ((update i ((a i).winner (t i)).1).1,(update i ((a i).winner (t i)).1).2,
    ((a i).piece (t i)).lots++(t i).dual,(a i).inactive (t i)++(t i).asleep) = encode ((a i).step (t i))
  unfold update Instance.step;dsimp only;cases ((a i).winner (t i)).1 <;> rfl

end Fixed
end Offline2087.Program
