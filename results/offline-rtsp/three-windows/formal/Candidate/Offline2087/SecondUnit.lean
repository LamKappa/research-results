import Candidate.Offline2087.ElectionCode
import Candidate.Offline2087.TownCall
namespace Offline2087
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Channel
section
variable {C V : Type} [DecidableEq C] [DecidableEq V]
def Town.further (b : Town C V) (q : Color.Fraction C V) (K : Nat) :=
  if 36/25 < b.extent q then Follow.choose (Follow.revisit b q K) (Follow.forest b q)
  else b.shortResult q K
def Town.recoveryTable (b : Town C V) (K : Nat) :=
  b.sys.solve.map fun v => b.further v K
theorem Town.Ready.further {b : Town C V} (h : b.Ready) {g : Paint C V} {a : V → C} {K : Nat}
    (m : b.Model g a K) :
    ∃ p, b.recoveryTable K=some p ∧ b.Complete p b.quota := by
  obtain ⟨q,t,u⟩ := m.solvable h
  refine ⟨b.further q K,by rw [Town.recoveryTable,t];rfl,?_⟩
  rw [Town.further]
  split
  · next k => exact Follow.variant h u k m
  · exact h.short_result u m (by grind)
def Town.recurring (b : Town C V) (K : Nat) :=
  (b.recoveryTable K).map (Stored.save b.sys.labels)

theorem Town.Ready.recurring (b : Town C V) (h : b.Ready) {g : Paint C V} {a : V → C} {K : Nat}
    (m : b.Model g a K) :
    ∃ l, b.recurring K=some l ∧ b.Complete (Stored.lookup [] l) b.quota := by
  obtain ⟨p,u,v⟩ := h.further m
  refine ⟨Stored.save b.sys.labels p,?_,?_⟩
  · rw [Town.recurring,u];rfl
  · have e : Stored.lookup [] (Stored.save b.sys.labels p)=p := by
      funext i
      exact Stored.saved _ (h.schedule.data.labels_full i) _
    rw [e];exact v
end

namespace InputTown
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
theorem further (h : InputTown n s C V b) (ok : ∀ i, (b i).Ready)
    (src : Source n s V (fun i => (b i).L (q i))) (valid : ∀ i, (b i).sys.Valid (q i))
    (k : Ready n s K) : Apply n s (fun i => (b i).further (q i) (K i)) := by
  let P := fun i => 36/25<(b i).extent (q i)
  have ready : Ready n s (fun i => decide (P i)) :=
    (k.const (36/25:Rat)).ratLt (src.extent h.metric)
  have cut (p : I → Prop) :
      Source (fun i : {i // p i} => n i.val) (fun i => s i.val) (fun i => V i.val)
        (fun i => (b i.val).L (q i.val)) :=
    src.pull Subtype.val (PT.id (h.tree.input.reindex Subtype.val))
  have tall := Follow.unit_code (h.cut P) (fun i => ok i.val) (cut P) (fun i => valid i.val)
    (fun i => i.property) (k.reindex Subtype.val)
  have le (j : {i // ¬P i}) : (b j.val).extent (q j.val)≤36/25 := by
    have v := j.property;unfold P at v;grind
  let N := fun i => ¬P i
  exact Program.branch ready
    tall
    ((h.cut N).short (fun i => ok i.val) (cut N) (fun i => valid i.val) le (k.reindex Subtype.val))

theorem recurring (h : InputTown n s C V b) (ok : ∀ i, (b i).Ready) (k : Ready n s K) :
    Calc n s (fun i => (b i).recurring (K i)) := by
  have t := h.chart.answer
  let F := fun i (u : Option (Stored.Table (Color.Key (C i) (V i)) Rat)) =>
    u.map (fun a => Stored.save (b i).sys.labels
      ((b i).further (Color.System.fromPoint (Stored.lookup 0 a)) (K i)))
  have none : Calc n s (fun i => F i Option.none) := PT.const h.tree.input .tip
  have data : Calc n s (fun i => F i (b i).sys.answer) := by
    apply t.option F none
    intro J y a w u ctx _
    let f := fun j => Color.System.fromPoint (Stored.lookup 0 (w j))
    have e (j) : (b (a j)).sys.solve=some (f j) := by rw [Color.System.solve,u j];rfl
    have p (j) : (b (a j)).sys.Valid (f j) := by
      have x := Color.System.solve_spec (ok (a j)).schedule.data
      rw [e j] at x;exact x
    have m := h.pull a ctx
    have res := m.further (fun _ => ok _) (m.conditioned e) p (k.pull a ctx)
    exact (m.chart.colors.data.save res).some
  exact data.same (fun i => by simp only [F,Town.recurring,Town.recoveryTable,Color.System.solve,Option.map_map];rfl)
end InputTown
end Offline2087

