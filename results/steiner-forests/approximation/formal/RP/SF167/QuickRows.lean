import RP.SF167.Quick
import RP.SF167.LineWidth
namespace R67.Solver
open Finset
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E]
    [QCode V] [QCode E] [QCode D] (g : Net V E D)
    {P F : Finset E} {es : List E} {x : E → ℚ}

open R67.Matrix

/-- On a certified short circuit, only the signed-flow LP at the
unbought root is necessary. Its block convention still includes all
physical zero-price edges. -/
def initialRows : Matrix.Problem E D :=
  ⟨Matrix.total g Matrix.Id.original, Matrix.root E D ++ Matrix.supports g g.free⟩

theorem initial_iff (x : E → ℚ) :
    (∃ z, Matrix.original z=x ∧ holds (initialRows g).rows z) ↔
      (∀ e, x e ≤ 1) ∧ ∃ w : E → ℚ, (∀ e, w e ≤ x e) ∧ g.Supports g.free w := by
  constructor
  · rintro ⟨z,rfl,h⟩
    obtain ⟨h0,h1⟩ := (both _ _ _).mp h
    obtain ⟨h2,h3⟩ := root_eq.mp h0
    exact ⟨h2,_,h3,(valid_equiv g).mpr ⟨_,(supports_eq g).mp h1⟩⟩
  rintro ⟨h0,w,h1,h2⟩
  obtain ⟨f,hf⟩ := (valid_equiv g).mp h2
  exact ⟨address x w f 0 0 0,rfl,
    (both _ _ _).mpr ⟨root_eq.mpr ⟨h0,h1⟩,(supports_eq g).mpr hf⟩⟩

theorem initial_all (hf : g.serves F) :
    ∃ z, Matrix.original z=Net.paidBits F ∧ holds (initialRows g).rows z := by
  have hc : g.completes g.free F := g.lift_serves hf subset_union_right
  obtain ⟨T,ht,hmin⟩ := g.residual_minimal hc
  refine (initial_iff g _).mpr ⟨?_,_,LP.true_mono ht,g.integral_flow hmin⟩
  intro i
  unfold Net.paidBits
  split <;> norm_num

theorem initial_price (hg : g.possible) (hall : ∀ i, i ∈ es) (ht : passes g es=true)
    {c : ℚ} (hc : c ∈ ValuesOf (initialRows g)) :
    g.bill (pre g es) ≤ (33567/20000)*c := by
  obtain ⟨z,hz,rfl⟩ := hc
  obtain ⟨_,w,hsub,hw⟩ := (initial_iff g (Matrix.original z)).mp ⟨z,rfl,hz⟩
  have h0 : (initialRows g).minimize.eval z=g.value (Matrix.original z) :=
    total_eq g _ _
  rw [h0]
  exact (guarded g hg hall ht (g.flow_cut hw)).trans (mul_le_mul_of_nonneg_left
    (LP.monotone hsub) (by norm_num))
end R67.Solver
