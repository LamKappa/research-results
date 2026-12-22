import RP.SF167.BothOpt
import RP.SF167.Support
import RP.SF167.Scale

/-! End-to-end named-demand guarantees for sparse, binary vertex IDs. -/
namespace R67.Input.Sparse
open Finset
variable {n : ℕ} (a : Instance n)

noncomputable def solve := Solver.solve a.core
noncomputable def draw (seed : ℕ) := Solver.sample a.core seed
def bits := Solver.seedLength a.Point a.ID
noncomputable def program := Solver.program a.core

theorem optimal_values (h : a.graph.possible) :
    ∃ H x z, solve a=some H ∧
      (∀ d : a.Name, a.graph.walk H (a.needs.get d).1 (a.needs.get d).2) ∧
      a.graph.forest H ∧ a.graph.Covers ∅ x ∧ Matrix.holds (program a).rows z ∧
      IsLeast (Solver.cutValues a.graph) (a.graph.value x:ℝ) ∧
      IsLeast (Matrix.realCosts (program a)) (((program a).minimize.eval z):ℝ) ∧
      a.graph.value x ≤ (program a).minimize.eval z ∧
      (program a).minimize.eval z ≤ a.graph.opt ∅ ∧
      a.graph.opt ∅ ≤ a.graph.bill H ∧
      a.graph.bill H ≤ (33567/20000) * (program a).minimize.eval z := by
  obtain ⟨H,x,z,he,hf,ht,hc,hz,h0,h1,h2,h3,h4,h5⟩ :=
    Solver.take_min _ (a.same_possible.mpr h)
  rw [a.same_opt] at h3 h4
  rw [a.same_ordinary] at h0
  exact ⟨H,x,z,he,(a.same_serves H).mp hf,(a.same_forest H).mp ht,
    a.same_capacity.mp hc,hz,h0,h1,h2,h3,h4,h5⟩

theorem approximation (h : a.graph.possible) :
    ∃ H, solve a=some H ∧
      (∀ d : a.Name, a.graph.walk H (a.needs.get d).1 (a.needs.get d).2) ∧
      a.graph.forest H ∧ a.graph.bill H ≤ (33567/20000)*a.graph.opt ∅ := by
  obtain ⟨H,_,_,he,hf,ht,_,_,_,_,_,hc,_,hu⟩ := optimal_values a h
  exact ⟨H,he,hf,ht,hu.trans (mul_le_mul_of_nonneg_left hc (by norm_num))⟩

theorem valid_for_all {F : Finset a.ID} (h : a.graph.serves F) :
    ∃ z, Matrix.original z=Net.paidBits F ∧ Matrix.holds (program a).rows z :=
  Solver.includes_all _ ((a.same_serves _).mpr h)

theorem genuine : (Matrix.realCosts (program a)).Nonempty ↔ a.graph.possible :=
  (Solver.lift_iff a.core).trans a.same_possible

theorem impossible (h : ¬a.graph.possible) :
    solve a=none ∧ (∀ seed, draw a seed=none) ∧
      (Matrix.realCosts (program a))=∅ ∧
      ¬∃ H, ∀ d : a.Name, a.graph.walk H (a.needs.get d).1 (a.needs.get d).2 := by
  have hn := mt a.same_possible.mp h
  exact ⟨(Solver.reject _ hn).1,fun j => (Solver.impossible _ hn j).1,
    Set.not_nonempty_iff_eq_empty.mp (fun hx => hn ((Solver.cut_feasible a.core).mp
      (hx.mono (Solver.project_same a.core)))),mt a.graph.possible_iff.mpr h⟩

theorem always (h : a.graph.possible) (j : ℕ) :
    ∃ H, draw a j=some H ∧
      (∀ d : a.Name, a.graph.walk H (a.needs.get d).1 (a.needs.get d).2) ∧
      a.graph.forest H := by
  obtain ⟨H,he,hf,ht⟩ := Solver.per_seed _ (a.same_possible.mpr h) j
  exact ⟨H,he,(a.same_serves H).mp hf,(a.same_forest H).mp ht⟩

theorem expected (h : a.graph.possible) :
    (∑ j : Fin (2^bits a), a.graph.bill ((draw a j.val).getD ∅)) ≤
      ((2^bits a:ℕ):ℚ) * ((33567/20000)*a.graph.opt ∅) := by
  rw [← a.same_opt]
  exact Solver.sampling _ (a.same_possible.mpr h)

theorem zero (h : a.graph.possible) (hz : a.graph.opt ∅=0) :
    ∃ H, solve a=some H ∧ (∀ j, draw a j=some H) ∧ a.graph.bill H=0 := by
  have h' := a.same_possible.mpr h
  exact ⟨_,Solver.zero a.core h' ((a.same_opt _).trans hz)⟩

def extent := 2 + 3*(a.edges.length+a.needs.length)

theorem extent_ok :
    Matrix.order a.edges.length (Fintype.card a.Point) a.needs.length ≤ extent a := by
  unfold extent Matrix.order
  have h := a.point_count
  omega

theorem budget : bits a ≤ a.edges.length*(430+8*widthOf (extent a)) := by
  let m := a.edges.length
  let v := Fintype.card a.Point
  let w := extent a
  have he : bits a = m*widthOf (need (m*v*Grid.size (m*v))) := by
    simp only [bits,m,v,Solver.seedLength,Instance.ID,Net.orderBound,Net.letterBound,Fintype.card_fin]
  have hc : m+v+a.needs.length+2 ≤ w := extent_ok a
  have hw : widthOf (m*v) ≤ 2 * widthOf w := by
    apply (width_iff ..).mpr
    rw [Nat.mul_comm 2,pow_mul,pow_two]
    have hu := (width_iff (widthOf w) w).mp le_rfl
    exact Nat.mul_le_mul ((show m ≤ w by omega).trans hu) ((show v ≤ w by omega).trans hu)
  rw [he]
  exact Nat.mul_le_mul_left _ ((need_width _).trans (show 430+4*widthOf (m*v) ≤
    430+8*widthOf w by omega))

theorem shape :
    (program a).rows.length ≤ Matrix.sizeAt a.edges.length (Fintype.card a.Point) a.needs.length ∧
    Matrix.Width (extent a ^ 2) (program a).rows := by
  have h := Solver.row_width a.core
  have h1 := Solver.row_count a.core
  simp only [Instance.ID,Instance.Name,Fintype.card_fin] at h h1
  exact ⟨h1,fun r hr => (h r hr).trans ((Matrix.order_width _ _ _).trans
    (Nat.pow_le_pow_left (extent_ok a) 2))⟩

private theorem print_at (l : ℕ) (h : ∀ {k} (b : Instance k), (program b).rows.length ≤
    b.edges.length*2+Matrix.countAt b.edges.length (Fintype.card b.Point) b.needs.length l) :
    ∃ c : ℕ, ∀ {k} (b : Instance k), (program b).rows.length ≤ c*extent b^2 ∧
      Solver.numberOfTerms (program b).rows ≤ c*extent b^4 := by
  refine ⟨1*2+Matrix.countAt 1 1 1 l,?_⟩
  intro k b
  have hr := ((h b).trans (Matrix.order_rows_aux ..)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (extent_ok b) 2))
  exact ⟨hr,Instance.product_bound (n:=extent b) hr (Solver.width_bound (shape b).2)⟩

theorem printed :
    ∃ c : ℕ, ∀ {k} (b : Instance k), (program b).rows.length ≤ c*extent b^2 ∧
      Solver.numberOfTerms (program b).rows ≤ c*extent b^4 :=
  print_at depth fun b => (shape b).1

end R67.Input.Sparse
