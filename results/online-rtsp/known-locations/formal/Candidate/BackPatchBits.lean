import Candidate.EndsRefill
namespace OnlineRTSP.Bit
open Network Stack
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {a : ∀ i, V i} {fixes need marks : ∀ i, List (V i)}
    {d : ∀ i, Space (V i)} {pending : ∀ i, V i → Bool}
    {rides : ∀ i, List (V i) × List (V i)}
variable {R q B cost bill : I → Rat} {st : ∀ i, List (V i × Rat)} {at0 : I → Rat}

variable {live left early : ∀ i, List (V i)} {kind : I → Bool}


theorem Calc.without (d : Calc n s vs) (other : Calc n s left) :
    Calc n s (fun i => (vs i).filter (fun v => decide (v ∉ left i))) := by
  apply d.filter
  intro z v ctx
  exact (v.member (other.pull Visit.i ctx)).not.same (fun _ => by simp)

theorem Pool.fillTargets (base : Pool n s pool) (high : Ready n s kind) (v : Calc n s live)
    (back : Calc n s late) :
    Calc n s (fun i => Refill.targets (kind i) (pool i) (live i) (late i)) := by
  have set := base.data.filter (fun i x => decide (x ∈ live i) || decide (x ∈ late i))
    (fun x c => (x.member (v.pull Visit.i c)).or (x.member (back.pull Visit.i c)))
  exact Calc.ifThen high v set

theorem Calc.fillStarts (root : Calc n s o) (high : Ready n s kind) (v : Calc n s live)
    (back : Calc n s late) :
    Calc n s (fun i => Refill.starts (kind i) (o i) (live i) (late i)) := by
  have set := back.filter (fun i x => decide (x ∈ live i))
    (fun x c => x.member (v.pull Visit.i c))
  exact Calc.ifThen high (root.cons set) (root.cons back)

theorem Pool.patch (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (high : Ready n s kind) (root : Calc n s o) (v : Calc n s live)
    (back : Calc n s late) :
    Calc n s (fun i => Refill.patch (d i) (kind i) (o i) (pool i) (live i) (late i)) := by
  have tree := base.forest (base.fillTargets high v back) (root.fillStarts high v back) root metric
  have pairs := base.repair v root metric tree
  exact Calc.ifThen high (tree.append pairs) (tree.append tree)

theorem Pool.fillPlan (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (high : Ready n s kind) (root : Calc n s o) (v : Calc n s live) (need : Calc n s left)
    (front : Calc n s early) (back : Calc n s late) :
    Calc n s (fun i => Refill.retain (d i) (kind i) (o i) (pool i) (live i)
      (left i) (early i) (late i)) := by
  have extra := base.patch metric high root v back
  have cover := (base.moves root (back.append root.singleton)).append extra
  have work := base.euler root cover
  exact (need.without (front.without v)).record work

omit dv fv in
theorem Pool.complementArc (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (root : Calc n s o) (need : Calc n s left) (share : Ready n s q) (z : Ready n s at0) :
    Calc n s (fun i => Refill.backward (d i) (o i) (left i) (q i) (at0 i)) := by
  have total := base.via root root need metric
  have a := base.stamps need root (z.const 0) metric
  have b := base.stamps need root total metric
  have portion := total.ratMul share
  exact (a.append b).window (z.ratAdd portion) (total.ratSub portion)

theorem Pool.refillSample (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (high : Ready n s kind) (root : Calc n s o) (v : Calc n s live) (need : Calc n s left)
    (share : Ready n s q) :
    Apply n s (fun i => Refill.sample (d i) (kind i) (o i) (pool i) (live i) (left i) (q i)) := by
  intro J z p x ctx val
  have room := base.pull p ctx
  have costs := metric.pull p ctx
  have o0 := root.pull p ctx
  have l := need.pull p ctx
  have ratio := share.pull p ctx
  have A := room.turnMarks l o0 costs ratio val.use
  have B := room.complementArc costs o0 l ratio val.use
  have N := v.pull p ctx
  exact (A.without N).pair (room.fillPlan costs (high.pull p ctx) o0 N l A B)

end OnlineRTSP.Bit
