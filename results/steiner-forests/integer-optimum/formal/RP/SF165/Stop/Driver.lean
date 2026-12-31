import RP.SF165.Stop.Balance
import RP.SF165.Stop.EndBill
import RP.SF165.Stop.Summary

/-! Enumerate every positive-length branch. The actual consumer cost
is used to select a winner. Every current state is itself also offered. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] {p q : V → ℚ} {x y : V}

namespace Domain
variable {d : Domain V E D} {s : State V E} {t : ℕ}
    {L : List (Contract V E)} {w : Contract V E}

variable [QCode E] {k : ℕ} {c : ℚ}
open R65.Stop.Units

def best (d : Domain V E D) (k : ℕ) (cost : Finset E → ℚ) :
    ℕ → ℕ → State V E → Finset E
  | _,0,s => s.1.1
  | t,n+1,s =>
    ForestDP.argmin cost
      ((univ : Finset Draw).serial.map fun j =>
        best d k cost (t+1) n (d.next k t s j)) s.1.1

theorem base (d : Domain V E D) (k : ℕ) (cost : Finset E → ℚ)
    (t n : ℕ) (s : State V E) :
    cost (d.best k cost t n s) ≤ cost s.1.1 := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [best];exact (ForestDP.minimum ..).2.1

theorem follows (d : Domain V E D) (k : ℕ) (cost : Finset E → ℚ)
    (t n : ℕ) (s : State V E) (j : Draw) :
    cost (d.best k cost t (n+1) s) ≤
      cost (d.best k cost (t+1) n (d.next k t s j)) := by
  rw [best]
  exact (ForestDP.minimum ..).2.2 _ (List.mem_map.mpr ⟨j,mem_serial.mpr (mem_univ _),rfl⟩)

theorem bound (hd : d.Ok) (hk : Band.Enough Band.shifts k)
    {cost : Finset E → ℚ} {f : d.Trial → ℚ}
    (hb : ∀ s : d.Trial, cost s.val.1.1 ≤ f s)
    (n t : ℕ) (s : d.Trial) :
    cost (d.best k cost t n s.val) ≤ ((flow hd hk).run t n s).eval f := by
  induction n generalizing t s with
  | zero => exact hb s
  | succ n ih =>
    rw [Flow.next]
    exact measure.lower (f:=fun j => ((flow hd hk).run (t+1) n
      ⟨d.next k t s.val j,next_ok hd s.property hk t j⟩).eval f)
      fun j => (d.follows k cost t n s.val j).trans (ih _ _)

structure Compared (d : Domain V E D) (hd : d.Ok) (k : ℕ)
    (hk : Band.Enough Band.shifts k) (T : ℚ) (e : Exposure) {I : Type}
    (q : R65.Stop.Table V d.Trial I) : Prop where
  live : q.live = d.points
  prizes : q.prize = d.p
  certified : q.Valid (flow hd hk) (origin hd) (mass d.p d.points) T e
  priceable : ∀ j < Cfg.N, ∀ r : d.Trial,
    d.affordable r.val j (q.price (flow hd hk) T e j r)

theorem evidence {T : ℚ} {e : Exposure} {I : Type} {hd : d.Ok}
    {hk : Band.Enough Band.shifts k} {q : R65.Stop.Table V d.Trial I}
    (h : d.Compared hd k hk T e q) (hT : mass d.p d.points ≤ 2*T)
    (cost : Finset E → ℚ) (hc : ∀ s : d.Trial,
      cost s.val.1.1 ≤ d.g.bill s.val.1.1 + d.g.rent s.val.1.1 s.val.2.2) :
    Clock.Evidence (mass d.p d.points) T (cost (d.best k cost 0 Cfg.N d.start)) e := by
  refine Flow.evidence _ h.certified hT d.balance (d.start_empty 0).le
    (fun j hj r => step hd r.property hk hj (h.priceable _ hj r)) ?_
  refine bound hd hk (cost:=cost) (f:=fun y => d.balance Cfg.N y +
    q.unspent (flow hd hk) y) ?_ Cfg.N 0 (origin hd)
  intro r
  have he : q.unspent (flow hd hk) r = mass d.p (d.fresh r.val) := by
    rw [Table.unspent,h.live,h.prizes,Flow.alone]
    change ∑ i ∈ d.points, d.p i * mark (i ∈ d.fresh r.val) = _
    have hs : d.fresh r.val ⊆ d.points := sdiff_subset
    rw [mass,← inter_eq_right.mpr hs,← sum_ite_mem]
    exact sum_congr rfl fun i hv => by by_cases hi : i ∈ d.fresh r.val <;> simp [mark,hi,hv]
  rw [he]
  exact (hc r).trans (end_bill hd r.property)

end Domain

end
end R65.Stop
