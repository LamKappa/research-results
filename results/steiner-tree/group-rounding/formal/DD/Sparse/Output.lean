import DD.Scale.Algorithm
import DD.Time.IO
namespace DD.Sparse
open KSum Physical BT BT.One Finset
noncomputable section

variable {g : Input} {d : ℝ} {P : Option (Finset (Edges g))}

theorem typed (ok : Scale.Certified (net g) (price g) (terms g).toFinset P d) (u : d < 23/18) :
    Output g (readback g P) := by
  have e : (∃ F, spans (graph g) F g.2.2.toFinset) ↔
      ∃ F, spans (net g) F (terms g).toFinset := exists_congr fun _ => feasible
  have m : P = none ↔ ¬ ∃ F, spans (graph g) F g.2.2.toFinset := ok.1.trans (not_congr e.symm)
  cases P with
  | none =>
    have no := m.mp rfl
    exact ⟨iff_of_true rfl no,fun h => (no h).elim⟩
  | some F =>
    obtain ⟨tr,b⟩ := ok.2 F rfl
    have sig := recovery tr
    have available : ∃ P, spans (graph g) P g.2.2.toFinset := ⟨F,sig.1⟩
    have t : Quality (graph g) g.2.2.toFinset (Scale.fee (price g)) F :=
      compare_all (Scale.nn (nonnegative g)) u sig (fun Q h => b Q (feasible.mp h))
    refine ⟨iff_of_false (by simp [readback,Words.framed]) (not_not.mpr available),?_⟩
    intro _
    refine ⟨canonical F,nodup_canonical F,rfl,parse_ids _,?_⟩
    rw [canonical_toFinset];exact t

def run (buy : ∀ g : Input, Scale.Engine (Support g) (Scale.Edge (Support g) (Edges g)))
    (W : ℕ) (g : Input) :=
  Scale.solve (buy g) (net g) (price g) (vertices g) (edges g) (terms g) (length g) W

theorem global_output
    (buy : ∀ g : Input, Scale.Engine (Support g) (Scale.Edge (Support g) (Edges g)))
    (W : ℕ) (u : 0 < W) (d : ℝ) (d0 : 0 ≤ d)
    (assured : ∀ g, Scale.Good (buy g) (2^W) d)
    (strong : d*(1+4/(W:ℝ)) < 23/18)
    (g : Input) (p : valid g) : Output g (readback g (run buy W g)) :=
  typed (Scale.solve_ok (assured g) d0 (net g) (vertex_full g) (edge_full g)
    (fitted g p) u (terms g)) strong

theorem equipped {buy : ∀ g : Input, Scale.Engine (Support g) (Scale.Edge (Support g) (Edges g))}
    {W : ℕ} (time : Realizable (run buy W)) (u : 0 < W)
    (d : ℝ) (d0 : 0 ≤ d) (assured : ∀ g, Scale.Good (buy g) (2^W) d)
    (strong : d*(1+4/(W:ℝ)) < 23/18) : Goal := by
  obtain ⟨p,q,r⟩ := machine time
  exact ⟨p,q,fun g v => deliver (r g) (global_output buy W u d d0 assured strong g v)⟩
end
end DD.Sparse
