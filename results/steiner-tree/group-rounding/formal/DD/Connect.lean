import DD.Tree
/-! Access to a set of real exits. The operations glue *one* family of
physical edge IDs and charge the union, including equal and parallel edges. -/
namespace DD
open KSum Physical Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : Network V E}
    {c : E → ℝ} {A B M N : Finset V} {u v : V} {x y : ℝ}

def Access (G : Network V E) (c : E → ℝ) (A M : Finset V) (x : ℝ) : Prop :=
  ∃ F : Finset E, bill c F ≤ x ∧ ∀ u ∈ A, ∃ v ∈ M, Reach G F u v

omit [DecidableEq V] in
theorem Access.free (sub : A ⊆ M) : Access G c A M 0 :=
  ⟨∅, by simp [bill], fun u hu => ⟨u,sub hu,.refl⟩⟩

omit [DecidableEq V] in
theorem Access.mono (a : Access G c A M x) (sub : B ⊆ A) (sup : M ⊆ N) (le : x ≤ y) :
    Access G c B N y := by
  obtain ⟨F,hf,h⟩ := a
  refine ⟨F,hf.trans le,fun z hz => ?_⟩
  obtain ⟨w,hw,p⟩ := h z (sub hz)
  exact ⟨w,sup hw,p⟩

omit [DecidableEq V] in
theorem Access.route (e : Normalize.Route G c u v x) :
    Access G c {u} {v} x := by
  obtain ⟨F,h,b⟩ := e
  refine ⟨F,b,?_⟩
  intro z hz
  rw [mem_singleton.mp hz]
  exact ⟨v,mem_singleton_self v,h⟩

theorem Access.fuse (a : Access G c A M x) (b : Access G c B N y)
    (hc : ∀ i, 0 ≤ c i) {D H : Finset V}
    (need : D ⊆ A ∪ B) (next : M ⊆ H ∪ B) (last : N ⊆ H) :
    Access G c D H (x+y) := by
  obtain ⟨F,hf,f⟩ := a
  obtain ⟨R,hr,r⟩ := b
  have final (v : V) (hv : v ∈ B) : ∃ z ∈ H, Reach G (F ∪ R) v z := by
    obtain ⟨z,hz,q⟩ := r v hv
    exact ⟨z,last hz,reach_mono G subset_union_right q⟩
  refine ⟨F ∪ R,(bill_union_le c _ _ hc).trans (add_le_add hf hr),fun v hv => ?_⟩
  rcases mem_union.mp (need hv) with l|l
  · obtain ⟨w,hw,p⟩ := f v l
    have p' := reach_mono G (subset_union_left (s₂:=R)) p
    rcases mem_union.mp (next hw) with m|m
    · exact ⟨w,m,p'⟩
    obtain ⟨z,hz,q⟩ := final w m
    exact ⟨z,hz,p'.trans q⟩
  · exact final v l

theorem Access.parallel (a : Access G c A M x) (b : Access G c B N y)
    (hc : ∀ e, 0 ≤ c e) : Access G c (A ∪ B) (M ∪ N) (x+y) :=
  a.fuse b hc (Subset.refl _) (Subset.trans subset_union_left subset_union_left) subset_union_right

theorem Access.discharge (a : Access G c A (insert u M) x)
    (b : Access G c (insert u B) N y) (hc : ∀ e, 0 ≤ c e) :
    Access G c (insert u (A ∪ B)) (M ∪ N) (x+y) := by
  refine a.fuse b hc ?_ ?_ subset_union_right
  · intro z hz
    rcases mem_insert.mp hz with eq|h
    · exact mem_union_right _ (mem_insert.mpr (.inl eq))
    rcases mem_union.mp h with m|m
    · exact mem_union_left _ m
    · exact mem_union_right _ (mem_insert_of_mem m)
  · intro z hz
    rcases mem_insert.mp hz with eq|m
    · exact mem_union_right _ (mem_insert.mpr (.inl eq))
    · exact mem_union_left _ (mem_union_left _ m)

theorem Access.raiseOpen (a : Access G c A (insert v M) x)
    (e : Normalize.Route G c u v y) (hc : ∀ i, 0 ≤ c i) :
    Access G c A (insert u M) (x+y) := by
  obtain ⟨F,h,b⟩ := e
  have t : Access G c {v} {u} y := .route ⟨F,reversePath h,b⟩
  refine a.fuse t hc subset_union_left ?_ (singleton_subset_iff.mpr (mem_insert_self ..))
  intro z hz
  rcases mem_insert.mp hz with eq|m
  · exact mem_union_right _ (mem_singleton.mpr eq)
  · exact mem_union_left _ (mem_insert_of_mem m)

theorem Access.raiseService (a : Access G c (insert v A) M x)
    (e : Normalize.Route G c u v y) (hc : ∀ i, 0 ≤ c i) :
    Access G c (insert u A) M (x+y) := by
  rw [add_comm]
  refine (Access.route e).fuse a hc ?_ (singleton_subset_iff.mpr
    (mem_union_right _ (mem_insert_self ..))) (Subset.refl _)
  intro z hz
  rcases mem_insert.mp hz with eq|m
  · exact mem_union_left _ (mem_singleton.mpr eq)
  · exact mem_union_right _ (mem_insert_of_mem m)
end DD
