import RP.SF167.Layers
/-! Each physical user row is supported in one true component. Factoring
out any set of actual edge rows preserves these independent projections. -/
namespace R67.Net
open Finset Submodule
noncomputable section
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq E] (g : Net V E D)
variable {P F G A : Finset E} {s : E → Mask D}
def owner (P F : Finset E) (e : E) := g.block (P ∪ F) (g.ends e).1
def target (P F : Finset E) (d : D) := g.block (P ∪ F) (g.ask d).1

theorem owned (h : g.Minimal P F) (hr : g.Routing P F s)
    {e : E} (he : e ∈ F) {d : D} (hne : s e d ≠ 0) :
    g.target P F d = g.owner P F e := by
  obtain ⟨l,hp,hf,hj,_⟩ := g.min_cut h he
  let C := g.owner P F e
  let f := fun x => if g.block (P ∪ F) x = C then l x else 0
  have hconst (i : E) (hi : i ∈ P ∪ F) (h1 : l (g.ends i).1 = l (g.ends i).2) :
      f (g.ends i).1 = f (g.ends i).2 := by
    simp only [f,g.block_eq.mpr (g.walk_edge hi),h1]
  have hp' : g.closed P f := fun i hi => hconst _ (mem_union_left _ hi) (hp _ hi)
  have hx : g.jump f e ≠ 0 := by
    have hy : g.block (P ∪ F) (g.ends e).2 = C :=
      (g.block_eq.mpr (g.walk_edge (mem_union_right P he))).symm
    have hz : g.block (P ∪ F) (g.ends e).1 = C := rfl
    unfold jump f
    rw [ite_eq_left hz,ite_eq_left hy]
    exact ne_zero_of_eq_one hj
  have heq := g.unique_row hr he hp' hx (fun i hi hn =>
    sub_eq_zero.mpr (hconst _ (mem_union_right _ hi) (hf i (mem_erase.mpr ⟨hn,hi⟩))))
  by_contra hne'
  have hl : g.block (P ∪ F) (g.ask d).1 ≠ C := hne'
  have h2 : g.block (P ∪ F) (g.ask d).2 ≠ C := fun h0 =>
    hl ((g.block_eq.mpr (h.serves d)).trans h0)
  apply hne
  rw [← heq]
  simp [sig,f,hl,h2]

variable [DecidableEq V]

def isolate (P F : Finset E) (C : Finset V) : Mask D →ₗ[Bit] Mask D where
  toFun w d := if g.target P F d = C then w d else 0
  map_add' x y := by funext d; split <;> simp_all
  map_smul' r x := by funext d; simp [mul_ite]

theorem isolate_row (h : g.Minimal P F) (hr : g.Routing P F s)
    {e : E} (he : e ∈ F) (C : Finset V) :
    g.isolate P F C (s e) = if g.owner P F e = C then s e else 0 := by
  funext d
  by_cases hi : s e d = 0
  · simp [isolate,hi,ite_apply]
  · simp [isolate,g.owned h hr he hi,ite_apply]

theorem isolate_rows (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F)
    (C : Finset V) :
    rows s G ≤ (rows s G).comap (g.isolate P F C) := by
  apply rows_le.mpr
  intro i hi
  rw [Submodule.mem_comap,g.isolate_row h hr (hg hi)]
  split
  · exact row_mem _ hi
  · exact Submodule.zero_mem _

theorem factors (h : g.Minimal P F) (hr : g.Routing P F s)
    (ha : A ⊆ F) (hg : G ⊆ F) (hd : Disjoint A G)
    (hn : ∀ i ∈ A, shortRow s G i ≠ 0) (hi : Set.InjOn (shortRow s G) A) :
    Factors (shortRow s G) (g.owner P F) A := by
  refine ⟨hn,?_,?_⟩
  · intro B hb
    exact g.class_bound h hr (hb.trans ha) hg (Disjoint.mono_left hb hd)
      (fun i h' => hn _ (hb h')) (hi.mono (fun _ h' => hb h'))
  · intro C
    let U := rows s G
    let L := g.isolate P F C
    refine ⟨U.mapQ U L (g.isolate_rows h hr hg C),?_⟩
    intro i hi'
    change U.mapQ U L _ (Submodule.Quotient.mk (s i)) = _
    rw [Submodule.mapQ_apply]
    unfold L
    rw [g.isolate_row h hr (ha hi')]
    split
    · rfl
    · exact map_zero U.mkQ

end
end R67.Net
