import RP.Exchange.Family

/-! Unconditional physical exchange theorem. No input expansion or locality
oracle is a hypothesis of the main statement. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section
variable {m d b n s W : ℕ} {ε : ℝ}

/-- The old edges form a tree on the center, the arms and their leaves.
The remaining vertices are star centers. All masks are admitted. -/
structure Physical (ε : ℝ) (m s W : ℕ) (g : Diagram d b n) : Prop where
  dimensions : 2 ≤ d ∧ n+2 = 2*d
  size : s ≤ Fintype.card (Vertex d b n) ∧ Fintype.card (Vertex d b n) ≤ W*s
  positive_cost : ∀ e : Edge d b n, 0 < price m e
  connected : ∀ v, g.route ∅ univ v root
  representation : ∀ P : Research.EdgeSet (Edge d b n), ∃ R A, kept R A = P
  tree : ∀ e, g.route ∅ ∅ (node e) root ∧ ¬g.route {e} ∅ (node e) (parent e)
  forest : ∀ x, ¬g.route univ (univ.erase x) (terminal x) (center (g.supplier x))
  stars : g.minimum m g.requested (kept univ univ)
  deficient : (2-ε)*(fee m (univ : Finset (Old d b n)) univ:ℝ) <
    (fee m (∅ : Finset (Old d b n)) ∅:ℝ)
  pairs : Admissible g g.requested ∧ Admissible g (OneClass d b n)
  serves : ∀ D, Admissible g D → g.graph.Feasible (kept ∅ ∅) D
  minimal : ∀ D, Admissible g D → ∀ R, g.graph.Feasible (kept R ∅) D → R = ∅
  gap : ∀ D, Admissible g D → (∃ P, g.minimum m D P) ∧
    ∀ P, g.minimum m D P → (2-ε)*(bill m P:ℝ) < (fee m (∅ : Finset (Old d b n)) ∅:ℝ)
  margin : ∀ D, Admissible g D → ∀ R A, g.graph.Feasible (kept R A) D →
    (g.hubs A).card ≤ s → 4*fee m (∅ : Finset (Old d b n)) ∅ + A.card ≤ 4*fee m R A
  cheaper : ∀ D, Admissible g D → ∀ R A, g.graph.Feasible (kept R A) D →
    fee m R A < fee m (∅ : Finset (Old d b n)) ∅ →
    Fintype.card (Vertex d b n) < W*(g.hubs A).card
  climb : ∀ D, Admissible g D → Barrier m s g D

theorem Family.physical {g : Diagram d b n} (w : Family ε m s g) :
    Physical ε m s (factor m d) g where
  dimensions := ⟨w.large,w.length⟩
  size := w.vertices
  positive_cost := positive m w.weight
  connected := g.all_connected (by have := w.large;omega)
  representation := from_edges
  tree e := ⟨g.old_connected e,g.old_acyclic w.large e⟩
  forest := g.star_acyclic
  stars := g.stars_opt m w.weight w.large
  deficient := w.high g.base_admissible (g.stars_opt m w.weight w.large)
  pairs := ⟨g.base_admissible,g.full_admissible⟩
  serves _ := g.old_extended
  minimal _ hd R hf := g.minimal R w.large (g.original hd hf)
  gap _ hd := ⟨g.optimum_exists m hd,fun _ => w.high hd⟩
  margin _ := w.pointwise
  cheaper _ hd r a hf hc := (w.strict hd r a hf hc).2
  climb _ := w.barrier

/-- Arbitrary accuracy, one fixed density and unbounded orders.
The factor W is an integer, so the forbidden fraction is 1/W. -/
theorem physical_theorem (ε : ℝ) (hε : 0 < ε) :
    ∃ m d n W : ℕ, 0 < W ∧ ∀ s : ℕ, 0 < s →
      ∃ (b : ℕ) (g : Diagram d b n), Physical ε m s W g := by
  obtain ⟨m,hm,he⟩ := parameters ε hε
  refine ⟨m,10*m,20*m-2,factor m (10*m), by unfold factor;omega,?_⟩
  intro s hs
  obtain ⟨b,g,hg⟩ := sizes (n:=20*m-2) hm he rfl (by omega) hs
  exact ⟨b,g,hg.physical⟩

end
end Exchange
