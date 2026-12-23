import Candidate.FirstTime
namespace OnlineRTSP.Bit
open Stack Route Network Deterministic

variable {I J : Type} {n : I → Nat} {s : I → Expr} {A : I → Launch}

def clockNumbers (A : Launch) :=
  (A.x,A.y,A.length,A.excess,A.L,A.B,A.c,A.a,A.k)

def Clocked (n : I → Nat) (s : I → Expr) (A : I → Launch) :=
  Ready n s (fun i => clockNumbers (A i))

theorem Clocked.pull (h : Clocked n s A) (p : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Clocked (fun j => n (p j)) z (fun j => A (p j)) :=
  Ready.pull h p ctx

theorem Clocked.price (h : Clocked n s A) {l c m z : I → Rat}
    (leg : Ready n s l) (last : Ready n s c) (old : Ready n s m) (reserve : Ready n s z) :
    Ready n s (fun i => Geo.delayValue (A i) (l i) (c i) (m i) (z i)) := by
  unfold Clocked clockNumbers at h
  have X := h.fst
  have Y := h.snd.fst
  have len := h.snd.snd.fst
  have E := h.snd.snd.snd.fst
  have tail := h.snd.snd.snd.snd
  have budget := tail.fst
  have B := tail.snd.fst
  have price := tail.snd.snd.fst
  have share := tail.snd.snd.snd.fst
  have k := tail.snd.snd.snd.snd
  have joint := leg.ratAdd last
  have debt := joint.ratSub X
  have sigma := joint.ratSub (last.ratAdd (leg.ratMin (last.ratMin (len.ratDiv (X.const 2)))))
  have first := debt.ratAdd reserve
  have second := ((((old.ratSub B).ratAdd debt).ratAdd E).ratSub sigma).ratSub
    ((X.ratSub Y).ratDiv (X.const 2))
  have third := ((price.ratAdd (((X.const 1).ratSub share).ratMul debt)).ratSub
    (budget.ratSub E)).ratSub (k.ratMul E)
  exact (X.const 0).ratMax (first.ratMax (second.ratMax third))

variable {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X Y : ∀ i, List (V i)} {d : ∀ i, Space (V i)}
    {P : ∀ i, Rules (V i)} {N M : I → Nat} {a b : ∀ i, V i}
    {legs paths : ∀ i, Series (V i)} {p : ∀ i, Leg (V i)} {ticket : ∀ i, Route.Record (V i)}
    {z y : ∀ i, Plan (V i)} {rows : ∀ i, List (Plan (V i))} {bundle : ∀ i, Bundle (V i)}

variable {profit : ∀ i, V i → Rat} {required : ∀ i, V i → Bool}
    {rack : ∀ i, V i → Tariff} {entry : ∀ i, V i × Plan (V i)}
    {project : ∀ i, V i → V i} {time rate : I → Rat} 
    {r : ∀ i, V i → Rat}


theorem Calc.pricesAt (h : Calc n s bundle) :
    Apply n s (fun i => Geo.quote1 (bundle i)) ∧ Apply n s (fun i => Geo.quote2 (bundle i)) := by
  constructor <;> intro J z p x ctx v
  · exact ((h.pull p ctx).lookup (ctx.const zeroTicket).calc v).snd.snd.snd.snd.fst
  · exact ((h.pull p ctx).lookup (ctx.const zeroTicket).calc v).snd.snd.snd.snd.snd

theorem Pool.delayRead (h : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (a : Clocked n s A) (groups : Calc n s X) :
    Apply n s (fun i => Geo.delayCost (d i) (A i) (X i)) := by
  intro J z p x ctx v
  have u := (h.pull p ctx).paidToll (metric.pull p ctx) v.snd.fst
  obtain ⟨f,g⟩ := v.snd.snd.pricesAt
  exact ((a.pull p ctx).price (u true) (u false) ((groups.pull p ctx).sumOn f)
    ((groups.pull p ctx).sumOn g)).calc

end OnlineRTSP.Bit
