import ST.Neighborhood
/-! Termination uses a strict comparison. In particular zero OPT does
not require dividing by the optimal value. -/
namespace ST.Problem
open KSum KSum.Physical KSum.BT Structure
variable {V E Q : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
    [DecidableEq Q] [Fintype Q] {g : Problem V E} {s : State V E} {O : Finset E}

theorem Feasible.low (h : g.Feasible Q s) (good : g.Good) (nt : g.terms.Nonempty)
    (o : Optimal g.graph g.terms 1 g.price O) :
    Physical.bill g.price O ≤ (Structure.bill s:ℝ) := by
  obtain ⟨X,sub,y⟩ := prune g.graph g.terms 1 ((quota_one nt).mpr (h.spans good))
  exact (o.2.2 X y.1 y.2.1).trans ((Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun e _ _ => good.nonneg e)).trans (h.real good).1)

variable [Enc V] [Enc E]

theorem iterate_valid (many : 2 ≤ g.terms.card) (a : g.Feasible Q g.initial) (n) :
    g.Feasible Q (g.iterate Q n) := by
  induction n with
  | zero => rw [iterate,Finset.inter_eq_left.mpr a.1];exact a
  | succ n ih => rw [iterate];exact ih.forward (Finset.card_pos.mp (by omega))

theorem Halt.same (h : g.Halt Q s) : g.step Q s = s := by
  unfold Halt at h
  rw [step,ite_eq_left h]

theorem continued {n : ℕ} (h : ¬g.Halt Q (g.iterate Q (n+1))) :
    ¬ g.Halt Q (g.iterate Q n) := by
  intro z; rw [iterate,z.same] at h; exact h z

theorem descent (good : g.Good) (many : 2≤g.terms.card)
    (o : Optimal g.graph g.terms 1 g.price O) (v : g.Feasible Q s)
    (h : ¬ g.Halt Q s) :
    (energy (g.step Q s):ℝ) + tolerance (Physical.bill g.price O) (g.terms.card-1) <
      (energy s:ℝ) := by
  unfold Halt at h
  rw [step,ite_eq_right h]
  have pos : tolerance (Physical.bill g.price O) (g.terms.card-1) ≤ (fee g.terms s:ℝ) := by
    rw [fee,tolerance];push_cast
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (v.low good (Finset.card_pos.mp (by omega)) o) (by norm_num))
      (by positivity)
  have e : (fee g.terms s : ℝ) < ((energy s - energy (g.best Q s) : ℚ):ℝ) := by
    exact_mod_cast lt_of_not_ge h
  rw [Rat.cast_sub] at e
  linarith

theorem running (good : g.Good) (many : 2≤g.terms.card)
    (o : Optimal g.graph g.terms 1 g.price O) (v : g.Feasible Q g.initial)
    (n : ℕ) (h : ¬g.Halt Q (g.iterate Q n)) :
    (energy (g.iterate Q n):ℝ) + n*tolerance (Physical.bill g.price O) (g.terms.card-1)
      ≤ (energy g.initial:ℝ) := by
  induction n with
  | zero => simp [iterate,Finset.inter_eq_left.mpr v.1]
  | succ n ih =>
    have fail := continued h
    rw [iterate,Nat.cast_succ]
    linarith [ih fail,descent good many o (iterate_valid many v n) fail]

theorem stop (good : g.Good) (many : 2≤g.terms.card)
    (o : Optimal g.graph g.terms 1 g.price O) (cap : 2 ≤ Fintype.card Q) :
    g.Feasible Q (g.result Q) ∧ g.Halt Q (g.result Q) := by
  obtain ⟨h,e⟩ := begin_spec good many o cap
  have y := iterate_valid many h g.fuel
  refine ⟨y,?_⟩
  unfold result
  by_contra fail
  let m := g.terms.card-1
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by unfold m;omega)
  have t : (g.fuel:ℝ) * tolerance (Physical.bill g.price O) m = 2*Physical.bill g.price O := by
    change (↑(2000000*m:ℕ):ℝ) * _ = _
    rw [tolerance];push_cast;field_simp
    ring
  have k := running good many o h g.fuel fail
  rw [show g.terms.card-1=m by rfl,t] at k
  have z := y.real good
  have zero : (energy (g.iterate Q g.fuel):ℝ) ≤ 0 := by linarith [z.2.1,z.2.2]
  have later := descent good many o y fail
  have zz := (y.forward (Finset.card_pos.mp (by omega))).real good
  have nn : 0 ≤ Physical.bill g.price O := Finset.sum_nonneg fun i _ => good.nonneg _
  have pn : 0 ≤ tolerance (Physical.bill g.price O) (g.terms.card-1) := by
    unfold tolerance;positivity
  linarith [zz.2.1,zz.2.2]

omit [Enc V] in
theorem Feasible.output (h : g.Feasible Q s) (good : g.Good) (many : 2 ≤ g.terms.card) :
    ∃ l, Decode.recover g.graph g.terms 1 (canonical (opened s)) = some l ∧ l.Nodup ∧
      Tree g.graph g.terms l.toFinset ∧
      Physical.bill g.price l.toFinset ≤ (Structure.bill s : ℝ) := by
  have nt := Finset.card_pos.mp (show 0 < g.terms.card by omega)
  obtain ⟨l,eq,r⟩ := Decode.recover_complete g.graph g.terms 1 (canonical (opened s))
    (by omega) ⟨1,le_rfl,by rw [canonical_toFinset];exact (quota_one nt).mpr (h.spans good)⟩
  have z := minimal_solution _ _ _ r.forest r.quota r.minimal
  have sb := r.subset
  rw [canonical_toFinset] at sb
  exact ⟨l,eq,r.nodup,⟨(quota_one nt).mp r.quota,r.forest,z.2.2,by omega⟩,
    (Finset.sum_le_sum_of_subset_of_nonneg sb (fun i _ _ => good.nonneg i)).trans
      (h.real good).1⟩
end ST.Problem
