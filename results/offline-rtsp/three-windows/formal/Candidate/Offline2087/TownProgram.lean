import Candidate.Offline2087.TownBuild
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

theorem short (h : InputTown n s C V b) (ok : ∀ i, (b i).Ready)
    (src : Source n s V (fun i => (b i).L (q i))) (valid : ∀ i, (b i).sys.Valid (q i))
    (cap : ∀ i, (b i).extent (q i)≤36/25) (k : Ready n s K) :
    Apply n s (fun i => (b i).shortResult (q i) (K i)) := by
  have a := h.single src k
  let P := fun i => (b i).extent (q i)≤1
  have ready : Ready n s (fun i => decide (P i)) := a.length.ratLe (k.const 1)
  have positive (i : {i // ¬P i}) : 0<(b i.val).extent (q i.val) := by
    have u := i.property;unfold P at u;grind
  have right := (a.cut (fun i => ¬P i)).output (fun i =>
    (ok i.val).blank (valid i.val) (cap i.val) (K i.val)) positive
  exact Program.branch ready (a.cut P).simple right

theorem result (h : InputTown n s C V b) (ok : ∀ i, (b i).Ready)
    (src : Source n s V (fun i => (b i).L (q i))) (valid : ∀ i, (b i).sys.Valid (q i))
    (k : Ready n s K) : Apply n s (fun i => (b i).result (q i) (K i)) := by
  let P := fun i => 36/25<(b i).extent (q i)
  have ready : Ready n s (fun i => decide (P i)) :=
    (k.const (36/25:Rat)).ratLt (src.extent h.metric)
  have cut (p : I → Prop) :
      Source (fun i : {i // p i} => n i.val) (fun i => s i.val) (fun i => V i.val)
        (fun i => (b i.val).L (q i.val)) :=
    src.pull Subtype.val (PT.id (h.tree.input.reindex Subtype.val))
  have tall := (h.cut P).triple (fun i => ok i.val) (cut P) (fun i => valid i.val)
    (fun i => i.property) (k.reindex Subtype.val)
  have le (j : {i // ¬P i}) : (b j.val).extent (q j.val)≤36/25 := by
    have v := j.property;unfold P at v;grind
  let N := fun i => ¬P i
  exact Program.branch ready
    (tall.choice (fun i => (ok i.val).tall (valid i.val) i.property _))
    ((h.cut N).short (fun i => ok i.val) (cut N) (fun i => valid i.val) le (k.reindex Subtype.val))
end Offline2087.InputTown
