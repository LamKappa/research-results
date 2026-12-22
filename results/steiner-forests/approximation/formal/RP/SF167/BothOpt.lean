import RP.SF167.CutMinimum
import RP.SF167.Projection
namespace R67.Solver
open Finset R67.Matrix
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E]
    [DecidableEq D] [QCode V] [QCode E] [QCode D] (g : Net V E D)

omit [Fintype D] [QCode V] [QCode D] [QCode E] [DecidableEq D] in
theorem cut_feasible : (cutValues g).Nonempty ↔ g.possible := by
  constructor
  · rintro ⟨_,x,_,hc,rfl⟩
    apply g.serves_iff.mpr
    intro l hl
    by_contra hn
    have hz (i) : g.cap l i=0 := by simp [Net.cap,Net.jump,hl _ (mem_univ i)]
    have := hc l hn
    norm_num [hz] at this
  intro hg
  obtain ⟨_,_,ht⟩ := cut_min g hg
  exact ⟨_,ht.1⟩

theorem project_same : realCosts (program g) ⊆ cutValues g := by
  rintro _ ⟨z,h,rfl⟩
  obtain ⟨_,hq,hc,hm⟩ := proj_real g h
  exact ⟨_,fun i => (hq i).1,hc,hm.symm⟩

theorem lift_iff : (realCosts (program g)).Nonempty ↔ g.possible := by
  constructor
  · exact fun h => (cut_feasible g).mp (h.mono (project_same _))
  exact fun hg => ⟨_,real_insert (feasible_opt _ hg)⟩

theorem attains (hg : g.possible) :
    ∃ z, holds (program g).rows z ∧ IsLeast (realCosts (program g))
      (((program g).minimize.eval z):ℝ) := by
  apply minimum _ ((lift_iff _).mpr hg)
  intro c hc
  obtain ⟨z,hz,_,rfl⟩ := project_same g hc
  exact sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast g.nn i) (hz i)

theorem take_min (hg : g.possible) :
    ∃ H x z, solve g=some H ∧ g.serves H ∧ g.forest H ∧
      g.Covers ∅ x ∧ holds (program g).rows z ∧
      IsLeast (cutValues g) (g.value x:ℝ) ∧
      IsLeast (realCosts (program g)) (((program g).minimize.eval z):ℝ) ∧
      g.value x ≤ (program g).minimize.eval z ∧
      (program g).minimize.eval z ≤ g.opt ∅ ∧
      g.opt ∅ ≤ g.bill H ∧ g.bill H ≤ (33567/20000) * (program g).minimize.eval z := by
  obtain ⟨H,he,hH,hf,hlo,hp⟩ := guarantee g hg
  obtain ⟨x,hx,hc⟩ := cut_min g hg
  obtain ⟨z,hz,hm⟩ := attains g hg
  exact ⟨H,x,z,he,hH,hf,hx,hz,hc,hm,
    Rat.cast_le.mp (hc.2 (project_same _ hm.1)),
    Rat.cast_le.mp (hm.2 (real_insert (feasible_opt _ hg))),hlo,hp _ ⟨z,hz,rfl⟩⟩

end
end R67.Solver
namespace R67.Input.Instance
variable {n : ℕ} (a : Instance n)

theorem exact_optima (hg : a.graph.possible) :
    ∃ H x z, a.solve=some H ∧ (∀ d : a.Name, a.graph.walk H (a.needs.get d).1 (a.needs.get d).2) ∧ a.graph.forest H ∧
      a.graph.Covers ∅ x ∧ Matrix.holds a.program.rows z ∧
      IsLeast (Solver.cutValues a.graph) (a.graph.value x:ℝ) ∧
      IsLeast (Matrix.realCosts a.program) ((a.program.minimize.eval z):ℝ) ∧
      a.graph.value x ≤ a.program.minimize.eval z ∧
      a.program.minimize.eval z ≤ a.graph.opt ∅ ∧
      a.graph.opt ∅ ≤ a.graph.bill H ∧ a.graph.bill H ≤ (33567/20000) * a.program.minimize.eval z :=
  Solver.take_min _ hg

theorem agreement :
    (∃ H, a.solve=some H) ↔ (Matrix.realCosts a.program).Nonempty := by
  rw [show (Matrix.realCosts a.program).Nonempty ↔ a.graph.possible from Solver.lift_iff _]
  constructor
  · rintro ⟨H,hH⟩
    by_contra h
    rw [(a.on_infeasible h).1] at hH
    contradiction
  intro h
  obtain ⟨H,he,_⟩ := a.on_feasible h
  exact ⟨H,he⟩
end R67.Input.Instance
