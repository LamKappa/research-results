import RP.SF167.Sample

/-! Public finite input. The last field of an arc stores denominator
minus one. Position in each input list is its permanent ID. -/
namespace R67.Input

structure Edge (n : ℕ) where
  left : Fin n
  right : Fin n
  num : ℕ
  pred : ℕ

def amount (x y : ℕ) : ℚ := (x:ℚ)/((y+1:ℕ):ℚ)

theorem represent (q : ℚ) (h : 0 ≤ q) : ∃ n k, amount n k = q := by
  refine ⟨q.num.toNat,q.den-1,?_⟩
  have h1 : (q.num.toNat:ℚ)=q.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)
  rw [amount,h1,Nat.sub_add_cancel q.den_pos,Rat.num_div_den]

structure Instance (n : ℕ) where
  edges : List (Edge n)
  needs : List (Fin n × Fin n)

namespace Instance
variable {n : ℕ} (a : Instance n)

abbrev ID := Fin a.edges.length
abbrev Name := Fin a.needs.length

def graph : Net (Fin n) a.ID a.Name where
  data := ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩
  ends i := ((a.edges.get i).left,(a.edges.get i).right)
  ask := a.needs.get
  cost i := amount (a.edges.get i).num (a.edges.get i).pred
  nn _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

noncomputable def solve := Solver.solve a.graph
def bits := Solver.seedLength (Fin n) a.ID
noncomputable def draw (seed : ℕ) := Solver.sample a.graph seed
noncomputable def program := Solver.program a.graph

theorem result : a.graph.returned a.solve (33567/20000) := Solver.deterministic _
theorem on_feasible (h : a.graph.possible) :
    ∃ H, a.solve=some H ∧
    (∀ d : a.Name, a.graph.walk H (a.needs.get d).1 (a.needs.get d).2) ∧
    a.graph.forest H ∧ a.graph.opt ∅ ≤ a.graph.bill H ∧
    ∀ c ∈ Matrix.ValuesOf a.program, a.graph.bill H ≤ (33567/20000)*c :=
  Solver.guarantee _ h

theorem on_infeasible (h : ¬a.graph.possible) :
    a.solve=none ∧ (∀ seed, a.draw seed=none) ∧
      ¬∃ H, ∀ d : a.Name, a.graph.walk H (a.needs.get d).1 (a.needs.get d).2 :=
  ⟨(Solver.reject _ h).1,fun seed => (Solver.impossible _ h seed).1,(Solver.reject _ h).2.2⟩

theorem lp_integer {H : Finset a.ID} (h : a.graph.serves H) :
    ∃ z, Matrix.original z=Net.paidBits H ∧ Matrix.holds a.program.rows z :=
  Solver.includes_all _ h

theorem lp_reachable (h : a.graph.possible) : a.graph.opt ∅ ∈ Matrix.ValuesOf a.program :=
  Solver.feasible_opt _ h

theorem all_draws (h : a.graph.possible) (seed : ℕ) :
    ∃ H, a.draw seed=some H ∧
    (∀ d : a.Name, a.graph.walk H (a.needs.get d).1 (a.needs.get d).2) ∧ a.graph.forest H :=
  Solver.per_seed _ h seed

theorem mean (h : a.graph.possible) :
    (∑ j : Fin (2^a.bits), a.graph.bill ((a.draw j.val).getD ∅)) ≤
      ((2^a.bits:ℕ):ℚ) * ((33567/20000)*a.graph.opt ∅) := Solver.sampling _ h

theorem seed_size : a.bits = a.edges.length *
    widthOf (need (a.edges.length*n * Grid.size (a.edges.length*n))) := by
  simp only [bits,Solver.seedLength,ID,Net.orderBound,Net.letterBound,Fintype.card_fin]

end Instance
end R67.Input
