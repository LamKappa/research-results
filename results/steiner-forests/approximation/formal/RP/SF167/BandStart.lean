import RP.SF167.BandChain
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {q : V → V → ℚ} {m n k : ℕ} {d : Table g N p L}


def basePrices (g : Net V E D) (N : Finset E) (x y : V) :=
  insert (g.bill N) ((N.filter fun i => g.ends i = (x,y) ∨ g.ends i = (y,x)).image g.cost)
def baseCost (g : Net V E D) (N : Finset E) (x y : V) :=
  (basePrices g N x y).min' (insert_nonempty _ _)

omit [DecidableEq E] in
theorem base_direct (he : g.StepEdge N i x y) :
    baseCost g N x y ≤ g.cost i :=
  min'_le (basePrices g N x y) _ (mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨he.1,he.2⟩,rfl⟩))

theorem base_loaded (hw : g.walk N x y) : g.rooted N x {y} (baseCost g N x y) := by
  have ha : baseCost g N x y ∈ basePrices g N x y := min'_mem _ _
  rcases mem_insert.mp ha with he|h
  · rw [he]
    exact ⟨N,Subset.refl _,le_rfl,fun v hv => by rwa [mem_singleton.mp hv]⟩
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  have h' : g.StepEdge N i x y := mem_filter.mp hi
  rw [← he]
  exact ⟨{i},singleton_subset_iff.mpr h'.1,by simp [bill],
    fun v hv => by rw [mem_singleton.mp hv]; exact h'.path⟩

theorem base_nn (x y : V) (hw : g.walk N x y) : 0 ≤ baseCost g N x y := (base_loaded hw).price

theorem trip_base (h : Trip g N (baseCost g N) x y c) : g.rooted N x {y} c := by
  induction h with
  | stay x => exact (rooted.empty _ _ _).head
  | go h => exact base_loaded h
  | thenGo _ _ ih ik =>
    exact (ih.fuse ik (mem_singleton_self _)).sub subset_union_right

theorem base_code (h : g.RootCode N x S c) (hy : y ∈ S) :
    ∃ a ≤ c, Trip g N (baseCost g N) x y a := by
  induction h with
  | spot h =>
    have he := mem_singleton.mp (h hy)
    subst y
    exact ⟨_,le_rfl,.stay _⟩
  | lift he _ ih =>
    obtain ⟨a,ha,hr⟩ := ih hy
    exact ⟨_,add_le_add (base_direct he) ha,
      (Trip.go (g.lift_walk he.path (singleton_subset_iff.mpr he.1))).thenGo hr⟩
  | fork hl hr _ ih ik =>
    rcases mem_union.mp hy with h'|h'
    · obtain ⟨a,ha,h⟩ := ih h'
      exact ⟨a,ha.trans (le_add_of_nonneg_right hr.real.price),h⟩
    · obtain ⟨a,ha,h⟩ := ik h'
      exact ⟨a,ha.trans (le_add_of_nonneg_left hl.real.price),h⟩

variable [Fintype V]
theorem start_table (g : Net V E D) (N : Finset E) (p : V → ℚ) :
    ∃ d : Table g N p ∅, d.Covers ∧ d.toll = routeCost g N (baseCost g N) := by
  have h := route_spec (g:=g) (N:=N) base_nn
  have hav (x y) (hw : g.walk N x y) :
      Packed g N p ∅ x {x,y} (routeCost g N (baseCost g N) x y) :=
    ⟨∅,Subset.refl _,_,(trip_base (h.real _ _ hw)).head.sub (by simp),
      by simp [net,value]⟩
  have hf (x y) (hw : g.walk N x y) :=
    (neg_nonpos.mpr (peak_nn p ∅)).trans ((h.real x y hw).nn base_nn)
  refine ⟨⟨_,hav,hf⟩,?_,rfl⟩
  intro x y A c ha hc
  have he := Subset.antisymm ha (empty_subset _)
  subst A
  obtain ⟨z,hz,code⟩ := hc.code
  obtain ⟨a,ha,hw⟩ := base_code code (mem_insert_self _ _)
  simpa [reduced,value] using (shortest h hw).trans (ha.trans hz)

end Band
end
end R67.Net
