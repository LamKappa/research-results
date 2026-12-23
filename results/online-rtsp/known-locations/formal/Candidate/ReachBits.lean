import Candidate.BothLayers
import Candidate.ScanPrecision
namespace OnlineRTSP.Bit
open Stack Network Branch
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Trail (V i)} {idx : I → Nat}


theorem Calc.freshTip (r : Calc n s roots) (z : Calc n s e) :
    Ready n s (fun i => beyond (roots i) (e i)) :=
  ((z.fst.member r).and (z.snd.member r).not).same (fun _ => by simp [beyond])

theorem Calc.oneMore (graph : Calc n s g) (r : Calc n s roots) :
    Calc n s (fun i => addOne (g i) (roots i)) := by
  have pick := graph.find (fun i => beyond (roots i)) (fun v ctx => (r.pull Visit.i ctx).freshTip v)
  have out := pick.option (fun i a => match a with
    | none => roots i
    | Option.some t => t.2::roots i) r (fun _ _ _ ctx v => v.snd.cons (r.pull _ ctx))
  exact out.same (fun i => by rw [addOne];cases (g i).find? (beyond (roots i)) <;> rfl)

theorem extend_count {W : Type} [DecidableEq W] (g : Graph W) (r : List W) (k : Nat) :
    (Branch.extend g r k).length ≤ r.length+k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Branch.extend,addOne]
    split
    · omega
    · rw [List.length_cons];omega

theorem Pool.flood (base : Pool n s pool) (data : Calc n s vs) (graph : Calc n s g)
    (r : Calc n s roots) :
    Calc n s (fun i => Branch.reach (vs i) (g i) (roots i)) := by
  have c := Bounded.const n 1
  have fuel := data.asDisplay.num
  have cap := ((base.bound.plus c).times (r.asDisplay.num.bound.plus fuel.bound)).plus c
  apply fuel.walk (fun i => Branch.extend (g i) (roots i)) r cap
  · intro i k le
    have v := extend_count (g i) (roots i) k
    apply Nat.le_trans (width_list (l:=Branch.extend (g i) (roots i) k)
      (fun _ _ => width_mem (base.full i _)))
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.le_refl _)
  · intro J z p k _ ctx _ t
    exact (graph.pull p ctx).oneMore t

theorem Pool.dark (base : Pool n s pool) (data : Calc n s vs) (graph : Calc n s g)
    (r : Calc n s roots) :
    Calc n s (fun i => Branch.unreachable (vs i) (g i) (roots i)) := by
  have seen := base.flood data graph r
  apply data.filter
  intro z x ctx
  exact (x.member (seen.pull Visit.i ctx)).not.same (fun _ => by simp)

theorem Pool.upstream (base : Pool n s pool) (data : Calc n s vs) (graph : Calc n s g)
    (point : Calc n s x) :
    Calc n s (fun i => ancestors (vs i) (g i) (x i)) := by
  apply data.filter
  intro z a ctx
  have r := (base.pull Visit.i ctx).flood (data.pull Visit.i ctx) (graph.pull Visit.i ctx) a.singleton
  exact (point.pull Visit.i ctx).member r

theorem Pool.sourcePart (base : Pool n s pool) (data : Calc n s vs) (graph : Calc n s g)
    (r : Calc n s roots) (root : Calc n s o) :
    Calc n s (fun i => block (vs i) (g i) (roots i) (o i)) := by
  have missed := base.dark data graph r
  have f : Apply n s (fun i => priority (vs i) (g i)) := by
    intro J z p x ctx v
    have list := (base.pull p ctx).upstream (data.pull p ctx) (graph.pull p ctx) v
    exact list.length.ofNat.calc
  exact base.upstream data graph (missed.cheapest (missed.headD root) f)

end OnlineRTSP.Bit
