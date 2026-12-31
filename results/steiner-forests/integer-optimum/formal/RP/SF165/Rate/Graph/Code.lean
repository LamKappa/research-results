import RP.SF165.Rate.Graph.Base
namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V] [Fintype E]
    {G : Ends V E} {v : E → M}

theorem combine_flag (v : E → M) [DecidableEq E] (A : Finset E) :
    combine v (flag A) = ∑ e ∈ A, v e := by
  change (∑ i, flag A i • v i) = _
  simp [flag,ite_smul]

theorem forward_zero (hc : PotentialCode v G.a G.b) (S : Finset V) :
    ∑ e ∈ G.cut S, v e = 0 := by
  rw [← combine_flag]
  exact (congrArg (combine v) (funext (fun i => G.cut_flag S i))).trans
    (LinearMap.mem_ker.mp (hc.forward (flag S)))

theorem backward_zero (hc : PotentialCode v G.a G.b) {A : Finset E}
    (h : ∑ e ∈ A, v e = 0) : ∃ S ⊆ G.verts, G.cut S = A := by
  have hh := LinearMap.mem_ker.mpr ((combine_flag v A).trans h)
  obtain ⟨t,ht⟩ := hc.backward (flag A) hh
  let S := G.verts.filter fun x => t x ≠ 0
  refine ⟨S,filter_subset _ _,?_⟩
  ext e
  have hv : e ∈ A ↔ t (G.a e) ≠ t (G.b e) := by
    rw [← sub_ne_zero,← ht]
    simp [flag]
  rw [hv]
  rcases bit_cases (t (G.a e)) with ha|ha <;>
    rcases bit_cases (t (G.b e)) with hb|hb <;>
    simp [S,G.a_mem,G.b_mem,ha,hb]

namespace Code
variable (c : Code G v)
include c

theorem zero (S : Finset V) : ∑ e ∈ G.cut S, v e = 0 := forward_zero c.pc S
theorem cuts {A : Finset E} (h : ∑ e ∈ A, v e = 0) :
    ∃ S ⊆ G.verts, G.cut S = A := backward_zero c.pc h

theorem three {S : Finset V} (h : (G.cut S).Nonempty) : 3 ≤ (G.cut S).card := by
  obtain ⟨e,he⟩ := h
  have hw : flag (G.cut S) ≠ 0 := by
    intro hh
    simpa [flag,he] using congrFun hh e
  have hd := dependency_weight c.nonzero c.unique hw
    (LinearMap.mem_ker.mpr ((combine_flag v (G.cut S)).trans (c.zero S)))
  simpa [weight,flag,Ends.cut] using hd

theorem mincut {S : Finset V} (h₁ : ∃ x ∈ G.verts, x ∈ S)
    (h₂ : ∃ y ∈ G.verts, y ∉ S) : 3 ≤ (G.cut S).card :=
  c.three (c.connected.nonempty h₁ h₂)

end Code
end
end R65.Rate.Graph
