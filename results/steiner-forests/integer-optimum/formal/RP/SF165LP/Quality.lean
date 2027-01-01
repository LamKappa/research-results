import RP.SF165LP.Output
import RP.SF165LP.SparColumns

/-!
Statement on the original list of edges, with the *printed* sparse LP.
The witness for each minimum is rational, but the minimization is over
all real assignments. A redundant edge is allowed in an integral lift.
-/
namespace R65.Journal
noncomputable section
open R67 R67.Net R67.Matrix Finset Tempo.Source
open scoped Classical

structure Relaxation (s : Sheet) (M : R67.Matrix.Problem s.a.ID s.a.Name) : Prop where
  feasible : (realCosts M).Nonempty ↔ ∃ H, s.a.graph.serves H
  original_cuts : ∀ z, RealHolds M.rows z →
    CutPoint s.a.graph (realOriginal z) ∧
      M.minimize.real z = ∑ e,(s.a.graph.cost e:ℝ)*realOriginal z e
  binary : ∀ H : Finset s.a.ID,
    (∃ z, realOriginal z = (fun e => (paidBits H e:ℝ)) ∧ RealHolds M.rows z) ↔
      s.a.graph.serves H
  lift_integer : ∀ H, s.a.graph.serves H →
    ∃ y, original y = paidBits H ∧ holds M.rows y ∧ M.minimize.eval y = s.a.graph.bill H

structure Quality (s : Sheet) (M : R67.Matrix.Problem s.a.ID s.a.Name)
    (A : Finset s.a.ID) : Prop where
  demands : ∀ d : s.a.Name, s.a.graph.walk A (s.a.needs.get d).1 (s.a.needs.get d).2
  forest : s.a.graph.forest A
  fractional : ∀ z, RealHolds M.rows z →
    (s.a.graph.bill A:ℝ) ≤ (16563/10000:ℝ) * M.minimize.real z
  minima : ∃ (x : s.a.ID → ℚ) (z : Values s.a.ID s.a.Name),
      s.a.graph.Covers ∅ x ∧ (∀ i, x i ≤ 1) ∧ holds M.rows z ∧
      IsLeast (cutBox s.a.graph) (s.a.graph.value x:ℝ) ∧
      IsLeast (realCosts M) (M.minimize.eval z:ℝ) ∧
      s.a.graph.value x ≤ M.minimize.eval z ∧
      M.minimize.eval z ≤ s.a.graph.opt ∅ ∧ s.a.graph.opt ∅ ≤ s.a.graph.bill A ∧
      s.a.graph.bill A ≤ (16563/10000:ℚ)*M.minimize.eval z

variable (s : Sheet)

theorem projected (cert : App.Funds Rate.p3) : Relaxation s (Spar.compressed s) := by
  let g := s.a.core
  let es := Orders.order s.a.ID
  have hi := integers g cert
  refine ⟨?_,?_,?_,?_⟩
  · rw [Spar.sheet_real_costs]
    exact (real_feasible g (ledger g) (avg g) es (R65.depth Sale.M) hi).trans
      (s.a.same_possible.trans s.a.graph.possible_iff)
  · intro z hz
    have h := real_sound g (ledger g) (avg g) es (R65.depth Sale.M) z
      ((Spar.sheet_real_rows s z).mp hz)
    exact ⟨(same_cutPoint s.a _).mp h.1,(Spar.sheet_real_objective s z).trans h.2⟩
  · intro H
    simp only [Spar.sheet_real_rows]
    exact (real_binary g (ledger g) (avg g) es (R65.depth Sale.M) hi H).trans
      (s.a.same_serves H)
  · intro H hs
    obtain ⟨z,ho,hh⟩ := (matrix_spec g (ledger g) (avg g) es (R65.depth Sale.M) _).mp
      (hi H ((s.a.same_serves H).mpr hs))
    refine ⟨z,ho,(Spar.sheet_rat_rows s z).mpr hh,(Spar.sheet_rat_objective s z).trans ?_⟩
    exact (matrix_eval g (ledger g) (avg g) es (R65.depth Sale.M) z).trans
      ((congrArg g.value ho).trans (g.value_true H))

theorem solution (cert : App.Funds Rate.p3)
    {A : Finset s.a.ID} (ha : App.concrete s = some A) :
    Quality s (Spar.compressed s) A := by
  obtain ⟨hd,hf,_⟩ := (App.delivered s).2 A ha
  refine ⟨hd,hf,?_,?_⟩
  · intro z hz
    have hb := real_bound s.a.core (ledger s.a.core) (avg s.a.core) (Orders.order s.a.ID)
      (R65.depth Sale.M) (sheet_point s cert ha) z ((Spar.sheet_real_rows s z).mp hz)
    rw [Spar.sheet_real_objective]
    have hr : (Cfg.r:ℝ) = (16563/10000:ℝ) := by norm_num [Cfg.r]
    rw [hr] at hb
    exact hb
  obtain ⟨x,z,hx,hu,hz,hx',hz',hcut,hl,ho,hb⟩ := underlying_minima s cert ha
  refine ⟨x,z,hx,hu,(Spar.sheet_rat_rows s z).mpr hz,hx',?_⟩
  rw [Spar.sheet_real_costs,Spar.sheet_rat_objective]
  exact ⟨hz',hcut,hl,ho,hb⟩

end
end R65.Journal

