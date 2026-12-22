import RP.SF167.Refund

/-! Canonical representatives are selected only on the analysis side.
A whole class means all actual IDs with the same nonzero row modulo G. -/
namespace R67
noncomputable section
open Submodule Finset
open scoped Classical
variable {E M : Type} [DecidableEq E]

def reprOf (F : Finset E) (v : E → M) (i : E) :=
  if h : ∃ j ∈ F, v j=v i then h.choose else i

def reps [Zero M] (F : Finset E) (v : E → M) :=
  (F.filter fun i => v i ≠ 0).image (reprOf F v)

omit [DecidableEq E] in
theorem repr_spec {F : Finset E} (v : E → M) {i : E} (hi : i ∈ F) :
    reprOf F v i ∈ F ∧ v (reprOf F v i)=v i := by
  unfold reprOf
  split
  next h => exact h.choose_spec
  next => exact ⟨hi,rfl⟩

omit [DecidableEq E] in
theorem repr_eq {F : Finset E} (v : E → M) {i j : E} (hi : i ∈ F) (hj : j ∈ F)
    (he : v i=v j) : reprOf F v i = reprOf F v j := by
  have h1 : ∃ l ∈ F, v l = v i := ⟨i,hi,rfl⟩
  have h2 : ∃ l ∈ F, v l = v j := ⟨j,hj,rfl⟩
  let pick := fun (a : M) (h : ∃ l ∈ F, v l = a) => h.choose
  rw [reprOf,reprOf,dite_eq_left h1,dite_eq_left h2]
  change pick (v i) h1 = pick (v j) h2
  congr 1

theorem reps_subset [Zero M] (F : Finset E) (v : E → M) : reps F v ⊆ F := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact (repr_spec v (mem_filter.mp hj).1).1

theorem reps_nonzero [Zero M] {F : Finset E} {v : E → M}
    {i : E} (hi : i ∈ reps F v) : v i ≠ 0 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨h1,h2⟩ := mem_filter.mp hj
  rwa [(repr_spec v h1).2]

theorem reps_inj [Zero M] (F : Finset E) (v : E → M) : Set.InjOn v (reps F v) := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  have ha := (mem_filter.mp hx).1
  have hb := (mem_filter.mp hy).1
  rw [(repr_spec v ha).2,(repr_spec v hb).2]
  exact repr_eq _ ha hb

theorem repr_mem [Zero M] {F : Finset E} {v : E → M}
    {i : E} (hi : i ∈ F) (hn : v i ≠ 0) : reprOf F v i ∈ reps F v :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hn⟩,rfl⟩

namespace Net
variable {V D : Type} [DecidableEq V] [Fintype V] (g : Net V E D)
variable {P F G : Finset E} {s : E → Mask D}

theorem owner_preserved (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F)
    {i j : E} (hi : i ∈ F) (hj : j ∈ F) (hn : shortRow s G i ≠ 0)
    (he : shortRow s G i = shortRow s G j) :
    g.owner P F i = g.owner P F j := by
  let C := g.owner P F i
  let U := rows s G
  let L := g.isolate P F C
  let L' := U.mapQ U L (g.isolate_rows h hr hg C)
  by_contra hc
  have h1 : L' (shortRow s G i) = shortRow s G i := by
    change U.mkQ (L (s i)) = U.mkQ (s i)
    rw [show L (s i) = s i by
      unfold L C; rw [isolate_row _ h hr hi,ite_eq_left rfl]]
  have h2 : L' (shortRow s G j) = 0 := by
    change U.mkQ (L (s j)) = 0
    rw [show L (s j) = 0 by
      unfold L C; rw [isolate_row _ h hr hj,ite_eq_right (Ne.symm hc)],map_zero]
  exact hn (h1.symm.trans ((congrArg L' he).trans h2))

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem zero_class {e : E} : shortRow s G e = 0 ↔ s e ∈ rows s G :=
  Submodule.Quotient.mk_eq_zero _

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem classIDs_swap {i j : E} (he : shortRow s G i = shortRow s G j) :
    classIDs F s (rows s G) (s i) = classIDs F s (rows s G) (s j) := by
  unfold classIDs
  change (rows s G).mkQ (s i) = (rows s G).mkQ (s j) at he
  rw [he]

omit [Fintype V] [DecidableEq V] in
theorem reps_out (F G : Finset E) (s : E → Mask D) :
    Disjoint (reps F (shortRow s G)) G := by
  apply disjoint_left.mpr
  intro i hi hg
  exact reps_nonzero hi (zero_class.mpr (row_mem s hg))

end Net
end
end R67
