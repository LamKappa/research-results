import Candidate.Fields
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

theorem finite_mode (z : I→Rat) (v : Ready N s z) (u : Ready N s time) (p : Modes) :
    Listed N s (fun i => modeAt (z i) (time i) p) := by
  have a := v.ratLe (v.const (12/1000:Rat))
  have b := u.ratLe (v.const (2/100:Rat))
  cases p with
  | whole p => exact listed_const v.input (0,p)
  | slack p q =>
    exact (Listed.select a (listed_const v.input (1,p)) (listed_const v.input (2,q))).same
      (fun i => by simp [modeAt])
  | work p q r =>
    exact (Listed.select a (Listed.select b (listed_const v.input (3,p)) (listed_const v.input (4,q)))
      (listed_const v.input (2,r))).same (fun i => by simp [modeAt])

theorem ReadDock.requests (h : ReadDock N s m r L) :
    Listed N s (fun i => (m i).requests) := by
  have mass := h.bins.totals h.mu
  have count : Listed N s (fun i => activeCount (m i).groups) := Listed.choice_active mass
  have can : Ready N s (fun i => canPromote (m i).groups) :=
    mass.four (fun j i => singleton (bag (m i).groups j)) h.bins.single
  have y := h.launch
  unfold Clocked clockNumbers at y
  have stamp := y.snd.snd.snd.fst
  have sigma : Ready N s (fun i => spare (m i).launch (m i).offer) :=
    h.board.sigma.same (fun i => by rw [Dock.status,HeadRule.status,record_exact])
  have gate : Listed N s (fun i => modeAt (spare (m i).launch (m i).offer)
      (m i).launch.excess (m i).launch.cell.target.mode) := by
    apply h.cell.branch
    intro J p v eq
    exact (finite_mode _ (sigma.reindex p) (stamp.reindex p) v.target.mode).same
      (fun j => by dsimp only;rw [eq])
  have combo := (count.pair h.cell).pair (can.listed.pair gate)
  exact combo.map (fun q => request q.1.1.val q.1.2.target.wide q.2.2.2 q.2.1)

end OnlineRTSP.Bit

