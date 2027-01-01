import RP.SF165LP.Mean
import RP.SF165.Stop.FastProgram

/-! The LP writer can compute the terminal expectation from public data.
The horizon is fixed before the input. The recursion sums over draw labels
and keeps the current declared classes and prizes at every step. -/

namespace R65.Journal
noncomputable section
open QCode Finset R67 R67.Net R65.Stop R65.Stop.Fast Tempo.Joint
open scoped Classical

variable {I : Type} {m : I → Tempo.Scale} {x : I → Tempo.Word}
    {V E D : I → Type}
    [∀ i, QCode (V i)] [∀ i, QCode (E i)] [∀ i, QCode (D i)]
    [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)]
    {d : ∀ i, Domain (V i) (E i) (D i)} {s : ∀ i, State (V i) (E i)}

omit [∀ i, DecidableEq (E i)] in
theorem terminal_ready (hd : InHand m x d) (hs : Ready m x s) :
    Ready m x (fun i => terminalCharge (d i) (s i)) := by
  have hl : Ready m x (fun i => (d i).low (s i)) := by
    refine (hd.roots hs).setSum (fun i => (d i).adjusted (s i)) ?_
    intro J j y r v hv _
    have h' := hd.via r
    have u := hs.via r
    have clan := u.proj1.proj2.inter (h'.contacts.block u.proj2.proj1 hv)
    have prizes := clan.image (fun i => (s (j i)).2.2)
      (fun r' _ hw _ => (h'.graph.points.via r').readTable (u.proj2.proj2.via r') hw)
    exact ((Ready.fixed _ _ (0:ℚ)).insert prizes).peak.change fun i => by
      rw [dite_eq_left (insert_nonempty ..)]
      rfl
  have hf := (hd.points.diff hs.proj1.proj2).setSum (fun i => (d i).p)
    (fun r _ hv _ => (hd.graph.points.via r).readTable (hd.price.via r) hv)
  exact ((hd.graph.bill hs.proj1.proj1).add hl).add hf

theorem trialMean_ready (hd : InHand m x d) (hs : Ready m x s) (k t n : ℕ) :
    Ready m x (fun i => trialMean (d i) k t n (s i)) := by
  induction n generalizing I t with
  | zero => exact (terminal_ready hd hs).change fun i => by rw [trialMean]
  | succ n ih =>
    have noneCost := ih hd (hd.step hs k t (Ready.fixed m x (none : Units.Draw))) (t+1)
    have rest := (Fast.cells m x).setSum
      (fun i j => trialMean (d i) k (t+1) n ((d i).next k t (s i) (some j)))
      (fun r _ hj _ => ih (hd.via r) ((hd.via r).step (hs.via r) k t hj.some) (t+1))
    exact (((Ready.fixed m x Units.bulk).mul noneCost).add
      ((Ready.fixed m x Units.weight).mul rest)).change fun i => by
        rw [trialMean,Units.measure_eval]

variable {g : ∀ i, Net (V i) (E i) (D i)} {P : ∀ i, Finset (E i)}
    {h : ∀ i, History (E i)}

theorem mean_ready (hh : Tempo.Joint.Public m x g P h) (k : ℕ) :
    Ready m x (fun i => mean (g i) (P i) (h i) k) := by
  have hw := R65.Public.Cost.values hh.graph hh.trace
  have hd := Fast.input hh
    (hh.graph.points.table (R65.Public.Cost.credits hh.graph hw hh.trace))
    (hh.graph.points.table (R65.Public.Cost.rates hh.graph hw))
  exact trialMean_ready hd hd.start k 0 Cfg.N

end
end R65.Journal
