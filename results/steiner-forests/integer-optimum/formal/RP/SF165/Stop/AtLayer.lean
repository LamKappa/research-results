import RP.SF165.Stop.Integral

/-! Relate per-owner split cells and whole-graph walks at one exact
height. The connections used here are the real owner's edges except
for the active cuts, and strict-before virtual links. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

namespace Layer

def merged (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) (m : Mesh) (n : ℕ) :=
  F.filter fun i => i ∉ (sheet g F K p a w m (g.block F (g.ends i).1)).cuts n

def pool (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) (m : Mesh) (n : ℕ) :=
  merged g F K p a w m n ∪ present g K m n

theorem grows (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) (m : Mesh) (hn : n ≤ l) :
    pool g F K p a w m n ⊆ pool g F K p a w m l := by
  apply union_subset_union _ (present_next _ _ _ hn)
  intro i hi
  obtain ⟨hi',hh⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi',fun h => hh (Cut.Scan.descending _ hn h)⟩

theorem merged_sub (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) (m : Mesh) (n : ℕ) :
    merged g F K p a w m n ⊆ F := filter_subset _ _

theorem pool_sub (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) (m : Mesh) (n : ℕ) :
    pool g F K p a w m n ⊆ F ∪ K :=
  union_subset_union (merged_sub ..) (present_sub ..)

theorem projected (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) (m : Mesh) (n : ℕ) (U : Finset V) :
    merged g F K p a w m n ∩ g.partEdges F F U =
      g.partEdges F F U \ (sheet g F K p a w m U).cuts n := by
  ext e
  by_cases hu : e ∈ g.partEdges F F U
  · obtain ⟨he,hs⟩ := mem_filter.mp hu
    rw [merged,mem_inter,mem_sdiff,mem_filter,hs]
    simp [hu,he]
  simp [hu]

omit [Fintype V] [DecidableEq V] in
theorem promote_to (hf : g.forest (F ∪ K)) (hd : Disjoint F K)
    (hr : R ⊆ F) (ht : T ⊆ F) (hl : L ⊆ K) (hx : g.walk R x y) (hy : g.walk (T ∪ L) x y) :
    g.walk (T ∩ R) x y := by
  apply g.lift_walk (Rank.common hf (union_subset_union ht hl)
    (hr.trans subset_union_left) hy hx)
  intro i hi
  obtain ⟨hu,hv⟩ := mem_inter.mp hi
  exact mem_inter.mpr ⟨(mem_union.mp hu).resolve_right
    (fun he => disjoint_left.mp hd (hr hv) (hl he)),hv⟩

variable (h : Field g N F K p rank a t o w m)
include h

theorem inside (hu : U ∈ g.parts F) (hx : x ∈ U) (hy : y ∈ U) (n : ℕ) :
    g.walk (pool g F K p a w m n) x y ↔
      Same (sheet g F K p a w m U).side ((sheet g F K p a w m U).cuts n) x y := by
  rw [← (h.frozen hu).read (T:=(sheet g F K p a w m U).cuts n) (live_sub _ _) hx hy]
  change _ ↔ g.walk (g.partEdges F F U \ (sheet g F K p a w m U).cuts n) x y
  rw [← projected]
  exact ⟨fun he => promote_to h.forest h.separate (g.owned_sub ..)
    (merged_sub ..) (present_sub ..) (g.owned_joins hu x hx y hy) he,
    fun he => g.lift_walk he (inter_subset_left.trans subset_union_left)⟩

theorem real_same (hu : U ∈ g.parts F) (hx : x ∈ U) (hy : y ∈ U)
    (he : g.walk (pool g F K p a w m n) x y) :
    g.walk (merged g F K p a w m n) x y :=
  g.lift_walk (promote_to h.forest h.separate (g.owned_sub ..)
    (merged_sub ..) (present_sub ..) (g.owned_joins hu x hx y hy) he) inter_subset_left

theorem dead (hu : U ∈ g.parts F) (hd : peak p U ≤ m.time n) :
    g.partEdges F F U ⊆ merged g F K p a w m n := by
  intro i hi
  obtain ⟨hf,hb⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hf,?_⟩
  rw [hb]
  intro he
  have hr := (Cut.Scan.live_iff.mp (Cut.Scan.in_play (h.frozen hu).sound he)).2
  exact hr.not_ge ((h.root hu).2.trans_le hd)

end Layer

end
end R65.Stop
