import Candidate.RouteClock
namespace OnlineRTSP.Bit
open Stack Network Route
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X Y : ∀ i, List (V i)} {d : ∀ i, Space (V i)}
    {P : ∀ i, Rules (V i)} {N M : I → Nat} {a b : ∀ i, V i}
    {legs paths : ∀ i, Series (V i)} {p : ∀ i, Leg (V i)} {ticket : ∀ i, Route.Record (V i)}
    {z y : ∀ i, Plan (V i)} {rows : ∀ i, List (Plan (V i))} {bundle : ∀ i, Bundle (V i)}


theorem Ready.fixedLength {A : Type} [Codec A] {f : I → A} (g : Ready n s f) (k : Nat) :
    Unary n s (fun _ => k) := g.const (List.replicate k ())

omit dv fv in
theorem Pool.plain (h : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (x : Calc n s X) :
    MenuTime n s pool (fun i => Route.plain (d i) (X i))
      (fun i => places (X i).length) (fun i => resolution (X i).length) := by
  have dim := x.asDisplay.num
  have places := ((x.code.fixedLength 8).times dim).plus (x.code.fixedLength 4)
  have grid := (x.code.fixedLength factor).times (dim.plus (x.code.fixedLength 1))
  have rate := (x.diameter metric).ratDiv grid.value.ofNat
  exact ⟨h,metric,rate,(x.code.const false).calc.constant,
    (x.code.const [zeroTicket]).calc.constant,places,grid⟩

omit dv fv in
theorem Calc.readFirst (r : Calc n s z) (o : Calc n s a) :
    Calc n s (fun i => onePass (a i) (z i)) := by
  have v := r.fst
  have e : Calc n s (fun i => ([] : List (V i))) := PT.const o.input .tip
  let top := fun i => ((false:Color),a i,([] : List (V i)))
  have base : Calc n s top := (o.code.const false).calc.pair (o.pair e)
  exact (v.headD base).snd.snd.same (fun i => by unfold onePass;cases (z i).1 <;> rfl)

theorem Pool.oneChoices (h : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (x : Calc n s X) (root : Calc n s a) (spec : Accuracy) :
    Calc n s (fun i => Route.singleChoices (d i) (X i) (a i) spec) := by
  have plans := (h.plain metric x).book x spec 1
  have key := ((x.code.const true).calc.pair (root.pair root)).singleton
  have good := plans.filter (fun i t => decide (Route.signature t.1=[(true,a i,a i)]))
    (fun v ctx => ((h.pull Visit.i ctx).signature v.fst).eq (key.pull Visit.i ctx))
  unfold singleChoices singleBook
  apply good.map
  intro q v ctx
  exact ((x.erase root).pull Visit.i ctx).record (v.readFirst (root.pull Visit.i ctx))

theorem Pool.near (h : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (x : Calc n s X) (root : Calc n s a) (spec : Accuracy) :
    Calc n s (fun i => nearOrder (d i) (X i) (a i) spec) := by
  have options := h.oneChoices metric x root spec
  unfold nearOrder
  apply options.cheapest (x.erase root)
  intro J z p l ctx t
  have o := root.pull p ctx
  exact ((h.pull p ctx).via o o t (metric.pull p ctx)).calc

theorem Pool.initialOrder (h : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (root : Calc n s a) (J : Nat) :
    Calc n s (fun i => Geo.initialOrder (d i) (pool i) (a i) J) := by
  have body := h.decompose root metric J
  have keys : Calc n s (fun i => Geo.backbone (d i) (pool i)
    (Geo.seeds (d i) (pool i) (Geo.sparseFactor J)) (Geo.choosePair (d i) (pool i) (a i) J).2 (a i)) := by
    apply body.fst.same
    intro i;rw [Geo.decompose];cases Geo.choosePair (d i) (pool i) (a i) J;rfl
  exact h.near metric keys root (Geo.method J)

end OnlineRTSP.Bit
