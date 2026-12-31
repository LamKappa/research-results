import KSum.Physical
import Research.Replacement

/-! Physical IDs for the original graph.  Equivalence with the SF reach and
    replacement theorem, including the empty walk and parallel edges. -/
namespace DD
open KSum KSum.Physical
variable {V E : Type} [DecidableEq E] (G : Network V E)

def sf : Research.PhysicalGraph V E := ⟨G.ends⟩
def requests (T : Finset V) : V → V → Prop := fun s t => s ∈ T ∧ t ∈ T

theorem walk_iff (A : Finset E) (s t : V) :
    (sf G).Reach (active A) s t ↔ Reach G A s t := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | snoc _ hs ih => exact .tail ih hs
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact .snoc ih hs

theorem spans_iff (A : Finset E) (T : Finset V) :
    spans G A T ↔ (sf G).Feasible (active A) (requests T) := by
  constructor
  · intro h s t hst
    exact (walk_iff G A s t).mpr (h s hst.1 t hst.2)
  · intro h s hs t ht
    exact (walk_iff G A s t).mp (h ⟨hs,ht⟩)

theorem active_union (P Q : Finset E) :
    active (P ∪ Q) = Research.EdgeSet.union (active P) (active Q) := by
  funext e
  simp [active, Research.EdgeSet.union]

/-- Only the interface of an *actual* old solution may be used. -/
theorem substitute {P Q R : Finset E} {T : Finset V}
    (old : spans G (P ∪ Q) T)
    (fix : (sf G).Preserves (active P) (active Q) (active R) (requests T)) :
    spans G (P ∪ R) T := by
  rw [spans_iff, active_union] at old ⊢
  exact (sf G).feasible_replace old fix

variable [DecidableEq V]

def vertices (T : Finset V) (A : Finset E) :=
  T ∪ A.image (fun i => (G.ends i).1) ∪ A.image (fun i => (G.ends i).2)

def Tree (T : Finset V) (A : Finset E) : Prop :=
  spans G A T ∧ Forest G A ∧ spans G A (vertices G T A) ∧ (T.card ≤ 1 → A = ∅)

/-- Compare with all feasible physical supports, including ones with cycles. -/
def Quality (T : Finset V) (c : E → ℝ) (A : Finset E) : Prop :=
  Tree G T A ∧ ∃ opt : ℝ, IsLeast {z | ∃ H : Finset E, spans G H T ∧ bill c H = z} opt ∧
    (opt = 0 → bill c A = 0) ∧ (0 < opt → bill c A < (23/18:ℝ) * opt)

theorem vertex_small {T : Finset V} {A : Finset E} (ok : Tree G T A)
    (h : T.card ≤ 1) : vertices G T A = T ∧ A = ∅ := by
  have a := ok.2.2.2 h
  exact ⟨by simp [a, vertices], a⟩

end DD
