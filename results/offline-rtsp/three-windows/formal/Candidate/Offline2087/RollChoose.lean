import Candidate.Offline2087.ApplyCases
import Candidate.Offline2087.RollCode

namespace Offline2087.Roll.Data
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Circle Channel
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

    {r : ∀ i, Roll (C i) (V i)} {a : I → Circle.Cell} {H : I → Rat}

omit dc fc dv fv in
theorem cut (h : Data n s C V r) (P : I → Prop) :
    Data (fun i : {i // P i} => n i.val) (fun i => s i.val)
      (fun i => C i.val) (fun i => V i.val) (fun i => r i.val) :=
  h.pull Subtype.val (PT.id (h.road.input.reindex Subtype.val))

theorem choice (h : Data n s C V r) (ok : ∀ i, (r i).Base) :
    Apply n s (fun i => (r i).chosen) := by
  let P := fun i => (r i).s<1 ∧ 1-(r i).s≤(r i).h
  have test : Ready n s (fun i => decide (P i)) :=
    ((h.start.ratLt (h.start.const 1)).and
      (((h.start.const 1).ratSub h.start).ratLe h.length)).same (fun _ => by
        apply Bool.eq_iff_iff.mpr;simp only [P,Bool.and_eq_true,decide_eq_true_eq])
  have pos (j : {i // P i}) : 0<(r j.val).h := by
    have t := j.property;unfold P at t;grind
  exact Program.branch test ((h.cut P).output (fun _ => ok _) pos) (h.cut (fun i => ¬P i)).simple
end Offline2087.Roll.Data
