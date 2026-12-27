import Candidate.Offline2087.OrbitCode
import Candidate.Offline2087.Itinerary
namespace Offline2087
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
structure AxisData {I : Type} (n : I → Nat) (s : I → Expr) (C : I → Type)
    [∀ i, Codec (C i)] (c : ∀ i, Axis (C i)) : Prop where
  labels : Pool n s (fun i => (c i).labels)
  seed : Calc n s (fun i => (c i).seed)
  live : Apply n s (fun i => (c i).live)
  left : Apply n s (fun i => (c i).left)

namespace AxisData
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {c : ∀ i, Axis (C i)} {x : ∀ i, C i} {z : ∀ i, V i} {t : I → Rat}
    {g f : ∀ i, Paint (C i) (V i)} {p : ∀ i, C i → List (V i)}
    {o : ∀ i, C i → V i} {d : ∀ i, Space (V i)}
    {l : ∀ i, List (Orbit.VisitAt (V i))} {u : ∀ i, List (V i)}

omit dc fc in
theorem pull (h : AxisData n s C c) {J : Type} {y : J → Expr} (k : J → I)
    (ctx : Ready (fun j => n (k j)) y (fun j => s (k j))) :
    AxisData (fun j => n (k j)) y (fun j => C (k j)) (fun j => c (k j)) :=
  ⟨h.labels.pull k ctx,h.seed.pull k ctx,h.live.pull k ctx,h.left.pull k ctx⟩

theorem rank (h : AxisData n s C c) (v : Calc n s x) :
    Ready n s (fun i => (c i).rank (x i)) := (Program.indexBits h.labels.data v).value

theorem place (h : AxisData n s C c) (p : Ready n s t) :
    Calc n s (fun i => (c i).place (t i)) := by
  have l := h.labels.data.filter (fun i => (c i).available (t i)) (by
    intro y v ctx
    have r := h.pull Visit.i ctx
    exact (r.live.atArg v).use.and (((r.left.atArg v).use).ratLe (p.pull Visit.i ctx)))
  apply l.cheapest h.seed (c:=fun i => (c i).prize)
  intro J y k v ctx a
  exact ((h.pull k ctx).rank a).ofNat.ratNeg.calc

omit dv fv in
theorem segment (h : AxisData n s C c) (data : Calc n s l) (whereAt : Calc n s x) :
    Calc n s (fun i => Orbit.walk (c i) (l i) (x i)) := by
  have z := data.filter (fun i a => decide ((c i).place a.2=x i))
    (fun a t => ((h.pull Visit.i t).place a.snd.use).eq (whereAt.pull Visit.i t))
  exact z.map (fun _ => Prod.fst) (fun v _ => v.fst)

omit dv fv in
theorem closed (base : Calc n s z) (w : Calc n s u) :
    Calc n s (fun i => Paint.closed (z i) (u i)) :=
  Program.moves base (w.append base.singleton)

omit dv fv in
theorem rides (h : AxisData n s C c) (data : Calc n s l) (root : Apply n s o) :
    Apply n s (fun i => Orbit.rides (c i) (o i) (l i)) := by
  intro J y k v ctx a
  have d := h.pull k ctx
  have r := d.segment (data.pull k ctx) a
  exact Calc.ifThen (d.live.atArg a).use (closed ((root.pull k ctx).atArg a) r)
    (PT.const a.input .tip)

omit dv fv in
theorem loopAt (j : Calc n s x) (base : Calc n s z) (w : Calc n s u) :
    Apply n s (fun i => Paint.loopAt (x i) (z i) (u i)) := by
  have g := closed base w
  intro J y k v ctx a
  have nil : Calc (fun i => n (k i)) y (fun i => ([] : Graph (V (k i)))) :=
    PT.const a.input .tip
  exact (Calc.ifThen ((j.pull k ctx).eq a) (g.pull k ctx) nil).same
    (fun _ => by simp only [Paint.loopAt,decide_eq_true_eq])

omit dv fv dc fc in
theorem append (x : Apply n s g) (y : Apply n s f) :
    Apply n s (fun i => Paint.append (g i) (f i)) := by
  intro J z k v ctx a
  exact ((x.pull k ctx).atArg a).append ((y.pull k ctx).atArg a)

omit dv fv in
theorem bill (h : AxisData n s C c) (price : Apply n s (fun i => fare (d i)))
    (plan : Apply n s g) (j : Calc n s x) :
    Ready n s (fun i => Paint.bill (c i) (d i) (g i) (x i)) := by
  apply h.labels.data.sumOn (f:=fun i v =>
    if (c i).rank (x i) ≤ (c i).rank v then Paint.fee (d i) (g i) v else 0)
  intro J y k v ctx a
  have b := (h.rank j).pull k ctx
  have u := (h.pull k ctx).rank a
  have q := ((plan.pull k ctx).atArg a).sumOn (price.pull k ctx)
  exact ((b.le u).ite q (b.const 0)).calc.same (fun _ => by simp only [decide_eq_true_eq];rfl)

end AxisData
end Offline2087
