import Candidate.TraceProgram
namespace OnlineRTSP.Bit
open Stack Network Branch
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Trail (V i)} {idx : I → Nat}


theorem Calc.untouched (p : Calc n s u) (q : Calc n s g) :
    Calc n s (fun i => Branch.untouched (u i) (g i)) :=
  q.filter (fun i e => !(entering (u i) e)) (fun v ctx => ((p.pull Visit.i ctx).enter v).not)

theorem Pool.gate (base : Pool n s pool) (data : Calc n s vs)
    (part : Calc n s u) (r : Calc n s roots) (road : Calc n s g) (free : Calc n s h) :
    Calc n s (fun i => Branch.gate (vs i) (u i) (roots i) (g i) (h i)) := by
  have visited := base.flood data (free.append (part.untouched road)) r
  apply road.find
  intro z e ctx
  exact ((part.pull Visit.i ctx).enter e).and (e.fst.member (visited.pull Visit.i ctx))

theorem Pool.restore (base : Pool n s pool) (data : Calc n s vs)
    (part : Calc n s u) (r : Calc n s roots) (m : Calc n s late) (road : Calc n s g) (free : Calc n s h) :
    Calc n s (fun i => Branch.restore (vs i) (u i) (roots i) (late i) (g i) (h i)) := by
  have l := base.gate data part m road free
  have k := base.gate data part r road free
  have entry := (Calc.ifThen l.isSome l k).same (a':=fun i =>
      preferred (vs i) (u i) (roots i) (late i) (g i) (h i)) (fun i => by
    rw [preferred];cases Branch.gate (vs i) (u i) (late i) (g i) (h i) <;> rfl)
  exact entry.optionList.append (free.append (part.untouched road))

variable {W : Type} [DecidableEq W] [Codec W]

omit [Codec W] in
theorem lift_split (vs roots late : List W) (t : Trail W) (v : Cut W) (g : Graph W) :
    liftBack vs roots late (t++[v]) g =
      Branch.restore vs v.1 roots late (liftBack vs roots late t g) v.2.1 := by
  induction t generalizing g with
  | nil => rfl
  | cons v t ih => rw [List.cons_append,liftBack,liftBack,ih]

theorem lift_len (vs roots late : List W) (t : Trail W) (g : Graph W) :
    (liftBack vs roots late t g).length ≤ g.length+width t := by
  induction t generalizing g with
  | nil => rw [liftBack];omega
  | cons v t ih =>
    rw [liftBack,width_cons]
    have d := bounded_restore vs v.1 roots late g v.2.1
    have a := ih (Branch.restore vs v.1 roots late g v.2.1)
    have b : v.2.1.length ≤ width v := by
      change _ ≤ width (v.1,v.2.1,v.2.2)
      rw [width_pair,width_pair]
      have := width_length v.2.1;omega
    omega

theorem Pool.liftBack (base : Pool n s pool) (data : Calc n s vs)
    (r : Calc n s roots) (m : Calc n s late) (tr : Calc n s trail) (road : Calc n s g) :
    Calc n s (fun i => Branch.liftBack (vs i) (roots i) (late i) (trail i) (g i)) := by
  apply tr.scan (fun i t => Branch.liftBack (vs i) (roots i) (late i) t (g i)) road
  · have cap := seq_budget (((Bounded.const n 2).times base.bound).plus (Bounded.const n 1))
      (road.asDisplay.num.bound.plus tr.bound)
    apply (cap.reindex Visit.i).le
    intro j
    have len := lift_len (vs j.i) (roots j.i) (late j.i) j.prev (g j.i)
    have eq : width (trail j.i)+1=width j.prev+width (j.a::j.rest) := by rw [j.eq,width_append]
    have := width_length (j.a::j.rest)
    apply Nat.le_trans (width_list (fun e _ => edge_width (base.full j.i) e))
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.le_refl _)
  · intro z c prev ctx
    have result := (base.pull Visit.i ctx).restore (data.pull Visit.i ctx) c.fst
      (r.pull Visit.i ctx) (m.pull Visit.i ctx) prev c.snd.fst
    exact result.same (fun _ => (lift_split ..).symm)

end OnlineRTSP.Bit
