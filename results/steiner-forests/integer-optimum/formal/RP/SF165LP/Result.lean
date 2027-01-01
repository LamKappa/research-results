import RP.SF165LP.Print
import RP.SF165LP.Quality
import RP.SF165.App.Theorem

/-!
A deterministic Steiner forest on original indices and a cost-dependent
linear program. The result is unconditional. The local payment hypotheses
are discharged with the verified price table used by the same algorithm.
-/
namespace R65.Journal
noncomputable section
open R67 R67.Net R67.Matrix Tempo.Source Tempo.Stack QCode Finset
open scoped Classical

/-- Every real LP point pays for this particular forest. All costs and
connectivity statements refer to the original input lists. -/
theorem guarantee (s : Sheet) :
    Relaxation s (Spar.compressed s) ∧
    (App.concrete s = none ↔ ¬∃ H,s.a.graph.serves H) ∧
    ∀ A,App.concrete s = some A → Quality s (Spar.compressed s) A :=
  ⟨projected s full_procurement,(App.delivered s).1,fun _ h => solution s full_procurement h⟩

/-- An explicit reading of the real minimum values and their rational
witnesses, including the case in which either cost is zero. -/
theorem ratio (s : Sheet) (A : Finset s.a.ID) (ha : App.concrete s=some A) :
    ∃ (Lcut L : ℚ), IsLeast (cutBox s.a.graph) (Lcut:ℝ) ∧
      IsLeast (realCosts (Spar.compressed s)) (L:ℝ) ∧
      Lcut ≤ L ∧ L ≤ s.a.graph.opt ∅ ∧ s.a.graph.opt ∅ ≤ s.a.graph.bill A ∧
      10000 * s.a.graph.bill A ≤ 16563 * L ∧
      (s.a.graph.opt ∅ = 0 → s.a.graph.bill A=0) := by
  obtain ⟨x,z,_,_,_,hx,hz,hc,hl,ho,hb⟩ := ((guarantee s).2.2 _ ha).minima
  refine ⟨_,_,hx,hz,hc,hl,ho,?_,((App.delivered s).2 A ha).2.2⟩
  linarith only [hb]

/-- The original edge vector has a lift if and only if its edge set is
feasible. In particular, free edges are not silently filled in. -/
theorem binary_projection (s : Sheet) (H : Finset s.a.ID) :
    (∃ z, realOriginal z = (fun e => (paidBits H e:ℝ)) ∧
      RealHolds (Spar.compressed s).rows z) ↔ s.a.graph.serves H :=
  (guarantee s).1.binary H

/-- The same fixed rational program can return both objects. The
implementation has polynomial bit time including input and output. -/
theorem steiner_forest :
    Tempo.Joint.Operational Sheet.count Sheet.bits Sheet.supply
      (fun s => word (App.concrete s,Spar.compressed s)) ∧
    ∃ K : ℕ, ∀ s : Sheet,
      (Spar.compressed s).rows.length + R67.Solver.numberOfTerms (Spar.compressed s).rows +
        (Spar.compressed s).minimize.terms.length + (Spar.columns (Spar.compressed s)).card ≤
          K * (s.a.edges.length + s.a.needs.length + 1)^2 ∧
      (∀ e, R67.Matrix.Id.original e ∈ Spar.columns (Spar.compressed s)) ∧
      (∀ w ∈ Spar.terms (Spar.compressed s), w.2 ≠ 0) ∧
      Relaxation s (Spar.compressed s) ∧
      (App.concrete s = none ↔ ¬∃ H,s.a.graph.serves H) ∧
      ∀ A,App.concrete s = some A → Quality s (Spar.compressed s) A :=
  ⟨combined_time, Spar.coefficient,fun s =>
    ⟨Spar.sheet_dimensions s,Spar.sheet_original_mem s,Spar.sheet_nonzero s,guarantee s⟩⟩

/-- The explicitly printed sparse table is uniquely decoded. -/
theorem write_matrix :
    ∃ b : Cmd, ∃ k : ℕ, ∀ s : Sheet,
      Complete b (encode s.supply) (Wire.table (Spar.compressed s))
        (min ((s.bits+2)^k) (((encode s.supply).length+2)^k)) ∧
      (∀ Z : R67.Matrix.Problem s.a.ID s.a.Name, ∀ u,
        Complete b (encode s.supply) (Wire.table Z) u → Z = Spar.compressed s) ∧
      (Wire.table (Spar.compressed s)).length ≤ ((encode s.supply).length+2)^k :=
  unique_matrix

end
end R65.Journal

