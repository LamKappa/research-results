import Candidate.LaunchBits
namespace OnlineRTSP.Bit
open Stack Route Network Deterministic
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X Y : ∀ i, List (V i)} {d : ∀ i, Space (V i)}
    {P : ∀ i, Rules (V i)} {N M : I → Nat} {a b : ∀ i, V i}
    {legs paths : ∀ i, Series (V i)} {p : ∀ i, Leg (V i)} {ticket : ∀ i, Route.Record (V i)}
    {z y : ∀ i, Plan (V i)} {rows : ∀ i, List (Plan (V i))} {bundle : ∀ i, Bundle (V i)}

variable {profit : ∀ i, V i → Rat} {required : ∀ i, V i → Bool}
    {rack : ∀ i, V i → Tariff} {entry : ∀ i, V i × Plan (V i)}
    {project : ∀ i, V i → V i} {time rate : I → Rat} {A : I → Launch}
    {r : ∀ i, V i → Rat}


omit dv fv in
theorem Rates.pull (h : Rates n s rack) (p : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Rates (fun j => n (p j)) z (fun j => rack (p j)) :=
  fun ⦃_ _⦄ k a q v => h (fun t => p (k t)) a (ctx.pull k q) v

omit dv fv in
theorem Rates.settle (h : Rates n s rack) (v : Calc n s ticket) :
    Calc n s (fun i => Geo.settle (rack i) (ticket i)) := by
  have price := h id (fun i => (ticket i).1) (PT.id v.input) v.fst
  have flag := price.left.ratEq (price.left.const 0)
  exact (Calc.ifThen flag (v.fst.pair (flag.const zeroTicket).calc) v).same
    (fun _ => by simp only [Geo.settle,decide_eq_true_eq,id])

omit dv fv in
theorem Rates.clean (h : Rates n s rack) (v : Calc n s entry) :
    Calc n s (fun i => Geo.reconciled (rack i) (entry i)) :=
  v.fst.pair (v.snd.fst.pair (v.snd.snd.map (fun i => Geo.settle (rack i))
    (fun t ctx => (h.pull Visit.i ctx).settle t)))

theorem Pool.issued (h : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (x : Calc n s X) (o : Calc n s a) (req : Apply n s required) (cost : Rates n s rack)
    (K : Rat) (nn : 0 ≤ K) :
    Calc n s (fun i => Geo.issued (d i) (X i) (a i) (required i) (rack i) K nn) := by
  let spec := Route.fixed K pairTolerance nn (by decide +kernel)
  have rows := (h.priced metric x req cost).allPairs x o spec
  exact rows.map (fun i => Geo.reconciled (rack i)) (fun v ctx => (cost.pull Visit.i ctx).clean v)

theorem Pool.awarded (h : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (a0 : Clocked n s A) (groups : Calc n s Y)
    (x : Calc n s X) (o : Calc n s a) (req : Apply n s required) (cost : Rates n s rack)
    (K : Rat) (nn : 0 ≤ K) :
    Calc n s (fun i => Geo.awarded (d i) (A i) (Y i) (X i) (a i) (required i) (rack i) K nn) := by
  have menu := h.issued metric x o req cost K nn
  have nil1 : Calc n s (fun i => ([] : Series (V i))) := PT.const o.input .tip
  have nil2 : Calc n s (fun i => ([] : Bundle (V i))) := PT.const o.input .tip
  exact menu.cheapest (menu.headD (o.pair (nil1.pair nil2))) (h.delayRead metric a0 groups)

end OnlineRTSP.Bit
