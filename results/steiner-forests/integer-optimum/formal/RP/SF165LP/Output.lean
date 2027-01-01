import RP.SF165LP.Compare
import RP.SF165LP.Real
/-! The LP and the original forest-valued function use exactly the same orders. -/
namespace R65.Journal
noncomputable section
open R67 R67.Net Finset Tempo.Source
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [DecidableEq D]
  [QCode V] [QCode E] [QCode D] (g : Net V E D)

theorem integers (cert : App.Funds Rate.p3) (H) (hs : g.serves H) :
    capacities g (paidBits H) := by
  have hg := g.possible_iff.mpr ⟨H,hs⟩
  exact (compare cert hg).all_edges _ hs

theorem solve_point (cert : App.Funds Rate.p3) (A : Finset E)
    (out : R65.solve g (Orders.order E) (App.offer Rate.p3 App.span g) = some A)
    (X : E → ℚ) (hl : capacities g X) :
    g.bill A ≤ Cfg.r*g.value X := by
  let es := Orders.order E
  let q := App.offer Rate.p3 App.span g
  let S := answer g es q g.free (R65.depth Sale.M)
  change g.finish es S=some A at out
  rw [Net.finish] at out
  by_cases hg : g.possible
  · rw [ite_eq_left hg] at out
    obtain rfl := Option.some.inj out
    have hv : g.completes g.free S := App.valid_at_depth g hg _ (Subset.refl _) _
    have hp := (g.prune_all es _ hv (fun e _ => Orders.listed _ e)).2.2
    apply hp.trans
    apply (g.union_le _ _).trans
    rw [g.free_zero,zero_add]
    exact (compare cert hg).fractional hl
  rw [ite_eq_right hg] at out
  cases out

variable (s : Sheet)

theorem sheet_point (cert : App.Funds Rate.p3)
    {A : Finset s.a.ID} (ha : App.concrete s = some A)
    (X : s.a.ID → ℚ) (hx : capacities s.a.core X) :
    s.a.core.bill A ≤ Cfg.r*s.a.core.value X :=
  solve_point s.a.core cert A ha X hx

theorem underlying_minima (cert : App.Funds Rate.p3)
    {A : Finset s.a.ID} (ha : App.concrete s = some A) :
    ∃ (x : s.a.ID → ℚ) (z : R67.Matrix.Values s.a.ID s.a.Name),
      s.a.graph.Covers ∅ x ∧ (∀ i, x i ≤ 1) ∧ R67.Matrix.holds (system s).rows z ∧
      IsLeast (cutBox s.a.graph) (s.a.graph.value x:ℝ) ∧
      IsLeast (R67.Matrix.realCosts (system s)) (((system s).minimize.eval z):ℝ) ∧
      s.a.graph.value x ≤ (system s).minimize.eval z ∧
      (system s).minimize.eval z ≤ s.a.graph.opt ∅ ∧ s.a.graph.opt ∅ ≤ s.a.graph.bill A ∧
      s.a.graph.bill A ≤ Cfg.r*(system s).minimize.eval z := by
  have hs := (s.a.same_serves A).mpr (((App.delivered s).2 A ha).1)
  obtain ⟨x,z,hx,h0,hz,lo,hi,hl,hg,hv,hb⟩ :=
    real_optima s.a.core (ledger s.a.core) (avg s.a.core) (Orders.order s.a.ID)
      (R65.depth Sale.M) (integers _ cert) hs (sheet_point s cert ha)
  rw [same_cutBox] at lo
  rw [s.a.same_opt] at hg hv
  exact ⟨x,z,s.a.same_capacity.mp hx,h0,hz,lo,hi,hl,hg,hv,hb⟩
end
end R65.Journal

