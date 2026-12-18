import RP.SF85.Straight
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}


variable {W W' : Finset (V × V)}

omit [Fintype V] in
theorem principal_covered (hp : g.Principal A₀ Q) (hs : g.important A₀ ⊆ B) :
    g.coversEdges Q B := by
  intro i hi
  obtain ⟨d,hd,he⟩ := hp.each _ hi
  obtain ⟨hx,hy⟩ := g.important_ends hd
  exact ⟨_,(g.users_mem (hs hx) (hs hy) (hp.on d hd)).mpr he⟩

omit [Fintype V] in
theorem same_strand (Q : Finset E) (B : Finset V) (W : Finset (V × V)) :
    g.SameUse Q B (g.strand Q B W) := by
  intro x hx y hy hw e he i hi h
  rw [← g.users_mem hx hy hw,(mem_filter.mp hi).2,← (mem_filter.mp he).2,g.users_mem hx hy hw]
  exact h

omit [Fintype V] in
theorem strand_sub (Q : Finset E) (B : Finset V) (W : Finset (V × V)) :
    g.strand Q B W ⊆ Q := filter_subset _ _

omit [Fintype V] in
theorem separate_strands (Q : Finset E) (B : Finset V) (hn : W ≠ W') :
    Disjoint (g.strand Q B W) (g.strand Q B W') :=
  disjoint_left.mpr fun _ h1 h2 => hn ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

omit [Fintype V] in
theorem strand_nonempty (hw : W ∈ g.labelsOf Q B) : (g.strand Q B W).Nonempty := by
  obtain ⟨i,hi,he⟩ := mem_image.mp hw
  exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩

omit [Fintype V] in
theorem strand_sum (Q : Finset E) (B : Finset V) (w : E → ℚ) :
    ∑ W ∈ g.labelsOf Q B, ∑ i ∈ g.strand Q B W, w i = ∑ i ∈ Q, w i :=
  sum_fiberwise_of_maps_to (g:=g.usersOf Q B) (fun _ h => mem_image_of_mem _ h) w

omit [Fintype V] in
theorem projection_traces (Q : Finset E) (i : E) (h : B ⊆ U) :
    g.usersOf Q B i = g.usersOf Q U i ∩ (B ×ˢ B) := by
  ext p
  simp only [usersOf,mem_inter,mem_filter,mem_product]
  exact ⟨fun he => ⟨⟨⟨h he.1.1,h he.1.2⟩,he.2⟩,he.1⟩,fun he => ⟨he.2,he.1.2⟩⟩

omit [Fintype V] in
theorem strand_refine (hs : B ⊆ U) (he : W ∈ g.labelsOf Q U) :
    W ∩ (B ×ˢ B) ∈ g.labelsOf Q B ∧ g.strand Q U W ⊆ g.strand Q B (W ∩ (B ×ˢ B)) := by
  have h (i) (hi : i ∈ g.strand Q U W) : i ∈ g.strand Q B (W ∩ (B ×ˢ B)) :=
    mem_filter.mpr ⟨(mem_filter.mp hi).1,(g.projection_traces Q i hs).trans
      (congrArg (· ∩ (B ×ˢ B)) (mem_filter.mp hi).2)⟩
  obtain ⟨i,hi⟩ := g.strand_nonempty he
  exact ⟨mem_image.mpr ⟨i,mem_filter.mp (h _ hi)⟩,fun _ hi => h _ hi⟩

end
end R85.Net

