import Candidate.Offline2087.PenaltyCode
import Candidate.Offline2087.Variant
namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Channel Offer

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

    {r : ∀ i, Roll (C i) (V i)} {K : I → Nat} {a : ∀ i, Tape (V i)}
    {id : ∀ i, ArcId (V i)} {cell : I → Circle.Cell}
attribute [local irreducible] pick record main pre residual
theorem alternate (h : InputTown n s C V b) (ok : ∀ i, (b i).Ready)
    (src : Source n s V (fun i => (b i).L (q i))) (valid : ∀ i, (b i).sys.Valid (q i))
    (big : ∀ i, 36/25<(b i).extent (q i)) (k : Ready n s K) :
    Roll.Data n s C V (fun i => revisit (b i) (q i) (K i)) := by
  have x := record_code h ok src valid big
  have z := Orbit.rotate_code (src.extent h.metric) (mid_code x.fst.fst.use) (h.orbit src)
  have first := Pre.program h.axis h.anchor z x.snd.fst
  have g : Calc n s (fun i => residual (b i) (q i)) := by
    unfold residual kept pairs
    exact (x.snd.snd.fst.append x.snd.snd.snd).append (h.tree.append h.tree)
  have m : Apply n s (fun i => main (b i) (q i)) := by
    unfold main
    exact Island.side_code h.chart.points g h.chart.start
  have opposite : Apply n s (fun i => off (b i) (q i)) :=
    fun ⦃_ _⦄ a _ ctx v => ((m.pull a ctx).atArg v).use.not.calc
  have trunk := Island.part_code g m
  have y := (Island.part_code g opposite).sumOn h.metric
  have cost := trunk.sumOn h.metric
  have path := src.vertices.euler src.root trunk
  have stage : Apply n s (fun i => pre (b i) (q i)) := by unfold pre shifted;exact first
  have est := Island.programs h.chart.points h.axis h.marks stage g opposite
  exact ⟨h,m,src.root,path,k.const 1,cost,(k.const Tail.a).ratAdd y,est,k⟩

end Offline2087.Follow
