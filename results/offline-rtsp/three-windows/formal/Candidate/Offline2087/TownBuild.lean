import Candidate.Offline2087.WholeUnit
import Candidate.Offline2087.RollChoose
namespace Offline2087.InputTown
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Channel
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {c : ∀ i, Axis (C i)} {x : ∀ i, C i} {z : ∀ i, V i} {t : I → Rat}
    {g f : ∀ i, Paint (C i) (V i)} {p : ∀ i, C i → List (V i)}
    {o : ∀ i, C i → V i} {d : ∀ i, Space (V i)}
    {l : ∀ i, List (Orbit.VisitAt (V i))} {u : ∀ i, List (V i)}
    {b : ∀ i, Town (C i) (V i)}
    {q : ∀ i, Color.Fraction (C i) (V i)}
    {w : ∀ i, Offer.Walks (V i)} {tree : ∀ i, Graph (V i)}
    {cover : ∀ i, List (V i)}

    {K : I → Nat}
omit dc fc dv fv in
theorem cut (h : InputTown n s C V b) (P : I → Prop) :
    InputTown (fun i : {i // P i} => n i.val) (fun i => s i.val)
      (fun i => C i.val) (fun i => V i.val) (fun i => b i.val) :=
  h.pull Subtype.val (PT.id (h.tree.input.reindex Subtype.val))

omit fc in
theorem single (h : InputTown n s C V b)
    (src : Source n s V (fun i => (b i).L (q i))) (k : Ready n s K) :
    Roll.Data n s C V (fun i => (b i).blankRoll (q i) (K i)) := by
  have u := src.static h.metric
  have p := Program.via h.metric src.root u
  have m := src.extent h.metric
  refine ⟨h,?_,src.root,u,p.ratDiv m,m,(m.const 1).ratSub (m.ratDiv (m.const 2)),?_,k⟩
  · intro J y a v ctx _
    exact (ctx.const true).calc
  · intro J y a v ctx t
    exact PT.const t.input .tip

attribute [local irreducible] Town.report Town.pre Town.residual
set_option maxHeartbeats 800000 in
theorem triple (h : InputTown n s C V b) (ok : ∀ i, (b i).Ready)
    (src : Source n s V (fun i => (b i).L (q i))) (valid : ∀ i, (b i).sys.Valid (q i))
    (big : ∀ i, 36/25<(b i).extent (q i)) (k : Ready n s K) :
    Roll.Data n s C V (fun i => (b i).tallRoll (q i) (K i)) := by
  obtain ⟨start,g⟩ := h.initial ok src valid big
  have m := Island.side_code h.chart.points g h.chart.start
  have off : Apply n s (fun i => (b i).off (q i)) :=
    fun ⦃_ _⦄ a _ ctx v => ((m.pull a ctx).atArg v).use.not.calc
  have trunk := Island.part_code g m
  have y := (Island.part_code g off).sumOn h.metric
  have cost := trunk.sumOn h.metric
  have path := src.vertices.euler src.root trunk
  have est := Island.programs h.chart.points h.axis h.marks start g off
  exact ⟨h,m,src.root,path,k.const 1,cost,(k.const Tail.a).ratAdd y,est,k⟩

end Offline2087.InputTown
