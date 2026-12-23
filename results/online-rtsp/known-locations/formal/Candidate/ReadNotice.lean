import Candidate.Notice
namespace OnlineRTSP.Bit
open Stack Network Route Deterministic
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

variable {se : ∀ i, List (Geo.Ball (V i))} {t : ∀ i, Geo.Stage (V i)}

variable {table : ∀ i, V i → Nat → Rat} {old : ∀ i, V i → List (V i)} {u : ∀ i, Geo.Ball (V i)}


def TrialBits (n : I → Nat) (s : I → Expr) (table : ∀ i, V i → Nat → Rat) :=
  ∀ k ∈ shares, Apply n s (fun i x => table i x k)

theorem Ground.ringCost (h : Ground n s d pool se) (stage : Scan n s se t)
    (x : Calc n s X) (l : Apply n s old) (v : Calc n s a) :
    Ready n s (fun i => Geo.residueAt (d i) (se i) (t i) (X i) (old i) (a i)) := by
  have flag := (v.member x).and (h.house stage v).isSome
  have length := h.vertices.via v v (l.atArg v) h.metric
  exact (flag.ite length (flag.const 0)).same (fun i => by simp [Geo.residueAt])

theorem Ground.lateValue (h : Ground n s d pool se) (stage : Scan n s se t)
    (o : Calc n s a) (mask : PendingBits n s r time) (label : Calc n s u) :
    Ready n s (fun i => Geo.localWait (d i) (pool i) (se i) (t i) (a i) (r i) (time i) (u i)) :=
  h.vertices.price (h.vertices.data.waiters (h.center stage o label) (h.cell stage label) mask) h.metric

theorem Ground.waitAt (h : Ground n s d pool se) (stage : Scan n s se t)
    (o : Calc n s a) (mask : PendingBits n s r time) (v : Calc n s b) :
    Ready n s (fun i => Geo.waitAt (d i) (pool i) (se i) (t i) (a i) (r i) (time i) (b i)) := by
  unfold Geo.waitAt
  apply Calc.use
  apply (h.house stage v).option (fun i q =>
    (q.map (Geo.localWait (d i) (pool i) (se i) (t i) (a i) (r i) (time i))).getD 0)
  · exact (o.code.const (0:Rat)).calc
  · intro J z k _ _ ctx label
    exact ((h.pull k ctx).lateValue (stage.pull k ctx) (o.pull k ctx) (Apply.pull mask k ctx) label).calc

theorem Ready.noticeBill {l b : I → Rat} (h : Ready n s l) (k : Nat) (g : Ready n s b) :
    Ready n s (fun i => Geo.tariffBill (l i) k (b i)) := by
  have cond := h.ratEq (h.const 0)
  have f := ((h.const (fraction k)).ratMul h).ratMin g
  exact (cond.ite (h.const 0) f).same (fun i => by simp [Geo.tariffBill])

theorem Ground.rates (h : Ground n s d pool se) (stage : Scan n s se t)
    (o : Calc n s a) (x : Calc n s X) (mask : PendingBits n s r time) (l : Apply n s old)
    (bills : TrialBits n s table)
    (law : ∀ i v, (Geo.notice (d i) (pool i) (se i) (t i) (a i) (X i) (r i)
      (time i) (old i) (table i) v).Trusted) :
    Rates n s (fun i => Geo.notice (d i) (pool i) (se i) (t i) (a i) (X i) (r i)
      (time i) (old i) (table i)) := by
  intro J z k v ctx input
  have g := h.pull k ctx
  have c := stage.pull k ctx
  have price := g.ringCost c (x.pull k ctx) (l.pull k ctx) input
  have late := g.waitAt c (o.pull k ctx) (Apply.pull mask k ctx) input
  exact ⟨(h.faces stage k v ctx input).use,price,late,
    fun j m => price.noticeBill j (bills j m k v ctx input).use,fun _ => law ..⟩

end OnlineRTSP.Bit
