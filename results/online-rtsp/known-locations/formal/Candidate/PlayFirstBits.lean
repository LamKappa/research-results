import Candidate.FinishBits
import Candidate.Sail
namespace OnlineRTSP.Bit
open Stack Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {a : ∀ i, V i} {fixes need marks : ∀ i, List (V i)}
    {d : ∀ i, Space (V i)} {pending : ∀ i, V i → Bool}
    {rides : ∀ i, List (V i) × List (V i)}
variable {R q B cost bill : I → Rat} {st : ∀ i, List (V i × Rat)} {at0 : I → Rat}

variable {se : ∀ i, List (Geo.Ball (V i))} {lower upper : ∀ i, Geo.Stage (V i)}
    {label : ∀ i, Geo.Ball (V i)} {r : ∀ i, V i → Rat} {time K : I → Rat}
    {left : ∀ i, V i → List (V i)}

variable {H line done : ∀ i, List (V i)} {look : ∀ i, V i → Rat}


theorem Ground.spare (g : Ground n s d pool se) (b : Scan n s se upper)
    (share : Ready n s q) (v : Calc n s label) :
    Ready n s (fun i => Geo.spareFor (d i) (pool i) (se i) (upper i) (label i) (q i)) :=
  ((share.const (3/2:Rat)).ratMul share).ratMul (g.vertices.price (g.cell b v) g.metric)

theorem Ground.initialRing (g : Ground n s d pool se) (b : Scan n s se upper) (root : Calc n s o)
    (v : Calc n s label) :
    Calc n s (fun i => Geo.firstRing (d i) (pool i) (se i) (upper i) (o i) (label i)) :=
  g.vertices.travel (g.cell b v) (g.center b root v) g.metric

omit dv fv in
theorem Calc.informed (people : Calc n s vs) (mask : Apply n s (fun i => Geo.laterThan (r i) (time i))) :
    Ready n s (fun i => (vs i).all (fun x => decide (r i x ≤ time i))) := by
  apply people.every
  intro J z p x ctx v
  exact (mask p x ctx v).use.not.calc.same
    (fun _ => by apply Bool.eq_iff_iff.mpr;simp [Geo.laterThan];grind)

theorem Ground.playFirst (g : Ground n s d pool se) (a : Scan n s se lower)
    (b : Scan n s se upper) (root : Calc n s o) (share : Ready n s q)
    (mask : Apply n s (fun i => Geo.laterThan (r i) (time i)))
    (data : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i) (K i))
    (v : Calc n s label) (ok : ∀ i, label i ∈ Geo.labelList (se i) (upper i)) :
    Calc n s (fun i => Geo.playFirst (d i) (pool i) (se i) (lower i) (upper i)
      (o i) (label i) (r i) (time i) (q i)) := by
  have here := g.cell b v
  have center := g.center b root v
  have ring := g.initialRing b root v
  have links := g.contacts a b root v
  have alloc := g.spare b share v
  have opt (i) := Geo.ring_valid (data i) (g.vertices.full i) (ok i)
  have use0 (i) := Geo.eligible_at (data i) (ok i) (opt i).2.1 (opt i).2.2.1 (opt i).2.2.2.1
  have trial := g.vertices.turnChoice here ring links center g.metric mask share alloc use0
  have pay := g.vertices.outlay center g.metric alloc trial
  have base := g.vertices.via center center ring g.metric
  have none0 : Calc n s (fun i => ([] : List (V i))) := PT.const v.input .tip
  have take := Calc.ifThen (pay.ratLe base) trial (none0.pair ring)
  exact (Calc.ifThen (here.informed mask) (ring.pair none0) take).same
    (fun _ => by simp only [Geo.playFirst,Geo.readyNow,Geo.choiceAt,decide_eq_true_eq];rfl)

omit dv fv in
theorem Calc.centerJob (v : Calc n s x) (clock : Ready n s time)
    (notice : Apply n s (fun i => Geo.laterThan (r i) (time i))) :
    Calc n s (fun i => Drive.centerJob (x i) (r i) (time i)) := by
  have go := clock.calc.pair (v.pair (clock.const true).calc)
  have blank : Calc n s (fun i => ([] : Drive.Script (V i))) := PT.const clock.input .tip
  exact (Calc.ifThen (notice.atArg v).use blank go.singleton).same (fun i => by
    simp only [Geo.laterThan,decide_eq_true_eq,Drive.centerJob,Drive.doJob]
    split <;> split <;> grind)

theorem Ground.insideStop (g : Ground n s d pool se) (a : Scan n s se lower)
    (b : Scan n s se upper) (root : Calc n s o) (share : Ready n s q)
    (dates : Apply n s r) (clock : Ready n s time)
    (data : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i) (K i))
    (v : Calc n s label) (ok : ∀ i, label i ∈ Geo.labelList (se i) (upper i)) (z : Calc n s x) :
    Calc n s (fun i => Geo.visitAt (d i) (pool i) (se i) (lower i) (upper i)
      (o i) (q i) (label i) (r i) (x i) (time i)) := by
  have mask : Apply n s (fun i => Geo.laterThan (r i) (time i)) :=
    fun ⦃_ _⦄ p y ctx w => ((clock.pull p ctx).ratLt (dates p y ctx w).use).calc
  have v0 := g.playFirst a b root share mask data v ok
  have B := g.spare b share v
  have duration := B.ratAdd ((B.const 0).ratMax ((g.vertices.via z z v0.fst g.metric).ratSub B))
  exact duration.calc.pair ((z.centerJob clock mask).append
    (g.vertices.carry g.metric z z clock v0.fst))

end OnlineRTSP.Bit
