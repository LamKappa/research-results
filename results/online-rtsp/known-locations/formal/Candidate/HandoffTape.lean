import Candidate.PickTime
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

variable {q : ∀ i, List (V i)} {l : ∀ i, List (V i)}

theorem Calc.onlyFirst (v : Calc N s l) (w : Calc N s q) :
    Calc N s (fun i => Geo.exclusive (l i) (q i)) := by
  apply v.filter
  intro z e ctx
  exact (e.member (w.pull Visit.i ctx)).not.same (fun _ => by simp)

theorem ReadDock.upfront (h : ReadDock N s m r L) (z : Calc N s v) :
    Calc N s (fun i =>
      let d := m i
      (d.former (v i)++[v i],Geo.exclusive (d.former (v i)) d.Q,
       Geo.frontLine (v i) (d.following (v i)) d.Q,v i,via d.d d.o (v i) (d.former (v i)))) := by
  obtain ⟨a,b⟩ := h.previous z
  have cut := h.raw.vertices.via h.root z a h.raw.metric
  have list := z.cons ((b.onlyFirst h.back).append (h.back.erase z))
  exact (a.append z.singleton).pair ((a.onlyFirst h.back).pair (list.pair (z.pair cut.calc)))

theorem ReadDock.hand (h : ReadDock N s m r L) (a : Action) :
    Calc N s (fun i => (m i).hand a) := by
  have ordinary := h.front.pair ((h.front.onlyFirst h.back).pair
    (h.back.pair (h.choice.fst.pair h.duration.1.calc)))
  cases a with
  | direct | bulk | keep | mix | measured | child => exact ordinary
  | front _ _ j _ _ => exact h.upfront (h.chair j)

end OnlineRTSP.Bit

