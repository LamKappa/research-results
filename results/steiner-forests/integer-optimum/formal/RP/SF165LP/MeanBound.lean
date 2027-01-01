import RP.SF165LP.Mean
import RP.SF165.App.Halt
import RP.SF165.Stop.Complete

/-! The comparison at the public pre-replay mean. In particular we do
not infer a bound on the mean from the bound on the best replay. -/

namespace R65.Journal
noncomputable section
open Finset R67 R67.Net R65.Stop
open scoped Classical

section Trial
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] [QCode E] {k : ℕ} {d : Domain V E D}

/-- Evaluating the public recursion agrees with the actual law on sound
states for any terminal payment equal to the specified public charge. -/
theorem trialMean_eval (hd : d.Ok) (hk : Band.Enough Band.shifts k)
    (f : d.Trial → ℚ) (hf : ∀ r, terminalCharge d r.val = f r)
    (t n : ℕ) (s : d.Trial) :
    trialMean d k t n s.val = ((Domain.flow hd hk).run t n s).eval f := by
  induction n generalizing t s with
  | zero => rw [trialMean, Flow.zero]; exact hf s
  | succ n ih =>
    rw [trialMean, Flow.next]
    exact Units.measure.congr fun j =>
      ih (t+1) ⟨d.next k t s.val j, Domain.next_ok hd s.property hk t j⟩

/-- The comparison table's unpaid prizes agree pointwise with the public
fresh-set calculation, and the terminal book uses the current class peaks. -/
theorem terminal_eq {T : ℚ} {e : Exposure} {I : Type} {hd : d.Ok}
    {hk : Band.Enough Band.shifts k} {q : R65.Stop.Table V d.Trial I}
    (h : d.Compared hd k hk T e q) (r : d.Trial) :
    terminalCharge d r.val = d.balance Cfg.N r + q.unspent (Domain.flow hd hk) r := by
  have fresh : q.unspent (Domain.flow hd hk) r = Units.mass d.p (d.fresh r.val) := by
    rw [Table.unspent,h.live,h.prizes,Flow.alone]
    change ∑ i ∈ d.points, d.p i * mark (i ∈ d.fresh r.val) = _
    have hs : d.fresh r.val ⊆ d.points := sdiff_subset
    rw [Units.mass,← inter_eq_right.mpr hs,← sum_ite_mem]
    exact sum_congr rfl fun i hv => by by_cases hi : i ∈ d.fresh r.val <;> simp [mark,hi,hv]
  rw [fresh,terminalCharge,Domain.balance,Domain.book,scale,Nat.sub_self,
    Clock.z_start,sub_self,zero_mul,one_mul,add_zero]

theorem trialMean_bound {T : ℚ} {e : Exposure} {I : Type} {hd : d.Ok}
    {hk : Band.Enough Band.shifts k} {q : R65.Stop.Table V d.Trial I}
    (h : d.Compared hd k hk T e q) (hT : Units.mass d.p d.points ≤ 2*T)
    (cost : Finset E → ℚ) (hc : ∀ s : d.Trial,
      cost s.val.1.1 ≤ d.g.bill s.val.1.1 + d.g.rent s.val.1.1 s.val.2.2) :
    cost (d.best k cost 0 Cfg.N d.start) ≤ trialMean d k 0 Cfg.N d.start ∧
    Clock.Evidence (Units.mass d.p d.points) T (trialMean d k 0 Cfg.N d.start) e := by
  let f := fun r : d.Trial => d.balance Cfg.N r + q.unspent (Domain.flow hd hk) r
  have hm (n : ℕ) : trialMean d k 0 n d.start =
      ((Domain.flow hd hk).run 0 n (Domain.origin hd)).eval
        (fun y => d.balance Cfg.N y + q.unspent (Domain.flow hd hk) y) :=
    trialMean_eval hd hk f (terminal_eq h) 0 n (Domain.origin hd)
  constructor
  · suffices lower : ∀ n : ℕ, cost (d.best k cost 0 n d.start) ≤ trialMean d k 0 n d.start from
      lower Cfg.N
    intro n
    refine (Domain.bound hd hk (cost:=cost) (f:=f) ?_ n 0 (Domain.origin hd)).trans_eq (hm n).symm
    intro r
    have he := (hc r).trans (Domain.end_bill hd r.property)
    have hb : d.book Cfg.N r.val = d.g.bill r.val.1.1 + d.low r.val := by
      rw [Domain.book,scale,Nat.sub_self,Clock.z_start,sub_self,zero_mul,one_mul,add_zero]
    rw [hb] at he
    exact he.trans_eq (terminal_eq h r)
  · refine Flow.evidence _ h.certified hT d.balance (d.start_empty 0).le
      (fun j hj r => Domain.step hd r.property hk hj (h.priceable _ hj r)) ?_
    exact le_of_eq (hm Cfg.N)

end Trial

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
    [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [QCode D] {k : ℕ}

/-- Any minimal completion, with the same history and allocation used
for the purchase comparison. The replay and the mean use the same trials. -/
theorem mean_bound (hk : Band.Enough Band.shifts k)
    (g : Net V E D) (P F : Finset E) (h : History E)
    (hz : g.free ⊆ P) (hn : ¬g.serves P) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (Y : ℚ) (T : Finset (Era V E)) (K : Finset (TrialID V E))
    (b : Finset V → Crown V)
    (hs : Public.Scene g P F h (Public.seats g P h) (Public.award g P h)
      (Public.lastName g P h) Y T K)
    (ha : Public.Allocation g P F (Public.seats g P h) (Public.award g P h)
      (Public.lastName g P h) T b) :
    g.bill (App.halt g P h k) ≤ mean g P h k ∧
    Clock.Evidence (2*g.volume h P) (g.bill F) (mean g P h k)
      (Public.Meter.read g P F T (Public.lastName g P h) b) := by
  let p := Public.award g P h
  let r := Public.priorityKey g P h
  have hr : Priority g (points p) r P h (Public.seats g P h) p := Public.priority hh _
  have hT : g.volume h P ≤ g.bill F :=
    (g.vol_cover hh g.nn (g.covers_true hf.serves)).trans_eq (g.value_true F)
  have hp : (points p).Nonempty := by
    by_contra hn'
    have hc := total_points hr.roster
    rw [Units.mass,not_nonempty_iff_eq_empty.mp hn',sum_empty] at hc
    exact (mul_pos (by norm_num : (0:ℚ) < 2) (Public.starts hh hz hn)).ne hc
  obtain ⟨v,hv⟩ := hp
  obtain ⟨R,K',hb,hsh⟩ := Transfer.scene hs ha hf
  obtain ⟨w,m,hw⟩ := hb.synchronized
  have hq := Domain.compare (sound_input hr.roster r) hk hw hsh hv
  rw [← total_points hr.roster]
  exact trialMean_bound hq (by
    change Units.mass p (points p) ≤ _
    rw [total_points hr.roster]
    exact mul_le_mul_of_nonneg_left hT (by norm_num)) (cost g P h) (rests hh hr)

end
end R65.Journal
