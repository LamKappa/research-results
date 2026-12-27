import Candidate.Offline2087.TownProgram
namespace Offline2087
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Channel

section
variable {C V : Type} [DecidableEq C] [DecidableEq V]

def Town.record (b : Town C V) (K : Nat) :=
  (b.certificate K).map (Stored.save b.sys.labels)

theorem Town.Ready.record (b : Town C V) (h : b.Ready) {g : Paint C V} {a : V → C} {K : Nat}
    (m : b.Model g a K) :
    ∃ l, b.record K=some l ∧ b.Complete (Stored.lookup [] l) b.quota := by
  obtain ⟨p,u,v⟩ := h.find m
  refine ⟨Stored.save b.sys.labels p,?_,?_⟩
  · rw [Town.record,u];rfl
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
theorem record (h : InputTown n s C V b) (ok : ∀ i, (b i).Ready) (k : Ready n s K) :
    Calc n s (fun i => (b i).record (K i)) := by
  have t := h.chart.answer
  let F := fun i (u : Option (Stored.Table (Color.Key (C i) (V i)) Rat)) =>
    u.map (fun a => Stored.save (b i).sys.labels
      ((b i).result (Color.System.fromPoint (Stored.lookup 0 a)) (K i)))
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
    have res := m.result (fun _ => ok _) (m.conditioned e) p (k.pull a ctx)
    exact (m.chart.colors.data.save res).some
  exact data.same (fun i => by simp only [F,Town.record,Town.certificate,Color.System.solve,Option.map_map];rfl)
end InputTown
end Offline2087
