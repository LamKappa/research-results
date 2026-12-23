import Candidate.StampBits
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


theorem Ready.teeth (x : Ready n s at0) (v : Ready n s R) (y : Ready n s cost) :
    Ready n s (fun i => Circle.teeth (at0 i) (R i) (cost i)) := by
  have t := x.ratAdd v
  exact x.cons ((x.ratSub y).cons (t.cons ((t.ratSub y).cons ((x.ratSub v).cons (x.nil _)))))

omit dv fv in
theorem Calc.teeth (input : Calc n s st) (v : Ready n s R) (y : Ready n s cost) :
    Calc n s (fun i => (st i).flatMap (fun x => Circle.teeth x.2 (R i) (cost i))) := by
  apply input.flatMap
  intro z p ctx
  exact (p.snd.use.teeth (v.pull Visit.i ctx) (y.pull Visit.i ctx)).calc

theorem Ready.points {l : I → List Rat} (x : Ready n s l) (v : Ready n s R) :
    Ready n s (fun i => Circle.points (l i) (R i)) := by
  unfold Circle.points
  apply v.cons;apply Calc.use
  apply x.calc.filter
  intro z p ctx
  exact ((ctx.const 0).ratLt p.use).and (p.use.ratLe (v.pull Visit.i ctx))

omit dv fv in
theorem Calc.window (seq : Calc n s st) (z : Ready n s at0) (h : Ready n s cost) :
    Calc n s (fun i => Circle.window (st i) (at0 i) (cost i)) := by
  have hi := z.ratAdd h
  have v := seq.filter (fun i x => decide (Circle.inside x.2 (at0 i) (cost i))) (by
    intro u a ctx
    exact (((z.pull Visit.i ctx).ratLe a.snd.use).and (a.snd.use.ratLt (hi.pull Visit.i ctx))).same
      (fun _ => by apply Bool.eq_iff_iff.mpr;simp only [Circle.inside,Bool.and_eq_true,decide_eq_true_eq]))
  exact v.map (fun _ => Prod.fst) (fun a _ => a.fst)

omit dv fv in
theorem Pool.offsets (h : Pool n s pool) (jobs : Calc n s need) (root : Calc n s o)
    (f : Apply n s (fun i => fare (d i))) (part : Ready n s q) :
    Ready n s (fun i => Circle.offsets (d i) (o i) (need i) (Network.via (d i) (o i) (o i) (need i)*q i)) := by
  have t := h.via root root jobs f
  have first := h.stamps jobs root (t.const 0) f
  exact (first.teeth t (t.ratMul part)).use.points t

omit dv fv in
theorem Pool.turnMarks (h : Pool n s pool) (jobs : Calc n s need) (root : Calc n s o)
    (f : Apply n s (fun i => fare (d i))) (part : Ready n s q) (time : Ready n s at0) :
    Calc n s (fun i => Geo.turnMarks (d i) (o i) (need i) (q i) (at0 i)) := by
  have t := h.via root root jobs f
  have first := h.stamps jobs root (t.const 0) f
  have second := h.stamps jobs root t f
  exact (first.append second).window time (t.ratMul part)

end OnlineRTSP.Bit
