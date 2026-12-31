import RP.SF167.QuoteChoice

/-! Finite recipes for a physical purchase. A named vertex can be
present without being claimed. Cost of a recipe counts with multiplicity,
so a union and cycle deletions can only make it cheaper. -/
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}


def StepEdge (g : Net V E D) (N : Finset E) (i : E) (x y : V) : Prop :=
  i ∈ N ∧ (g.ends i = (x,y) ∨ g.ends i = (y,x))

omit [DecidableEq V] [DecidableEq E] in
theorem StepEdge.turn (he : g.StepEdge N i x y) : g.StepEdge N i y x :=
  ⟨he.1,he.2.symm⟩
omit [DecidableEq V] in
theorem StepEdge.path (he : g.StepEdge N i x y) : g.walk {i} x y :=
  .snoc .refl ⟨i,by simp [paid],he.2⟩

inductive RootCode (g : Net V E D) (N : Finset E) : V → Finset V → ℚ → Prop
  | spot {x : V} {S : Finset V} (marks : S ⊆ {x}) : RootCode g N x S 0
  | lift {x y : V} {i : E} {S : Finset V} {c : ℚ}
      (step : g.StepEdge N i x y) (child : RootCode g N y S c) :
      RootCode g N x S (g.cost i+c)
  | fork {x : V} {S T : Finset V} {a b : ℚ}
      (left : RootCode g N x S a) (right : RootCode g N x T b) (sep : Disjoint S T) :
      RootCode g N x (S ∪ T) (a+b)

/-- A code rooted at x connecting marked S has a real readback. -/
def rooted (g : Net V E D) (N : Finset E) (x : V) (S : Finset V) (c : ℚ) :=
  ∃ F ⊆ N, g.bill F ≤ c ∧ ∀ v ∈ S, g.walk F x v

omit [DecidableEq V] in
theorem rooted.sub (h : g.rooted N x S c) (ht : T ⊆ S) : g.rooted N x T c := by
  obtain ⟨F,hf,hc,hw⟩ := h
  exact ⟨F,hf,hc,fun _ hv => hw _ (ht hv)⟩

omit [DecidableEq V] in
theorem rooted.up (h : g.rooted N x S c) (ht : c ≤ t) : g.rooted N x S t := by
  obtain ⟨F,hf,hc,hw⟩ := h
  exact ⟨F,hf,hc.trans ht,hw⟩

omit [DecidableEq V] in
theorem rooted.empty (g : Net V E D) (N : Finset E) (x : V) : g.rooted N x ∅ 0 :=
  ⟨∅,empty_subset _,(g.bill_empty).le,by simp⟩

theorem rooted.head (h : g.rooted N x S c) : g.rooted N x (insert x S) c := by
  obtain ⟨F,hf,hc,hw⟩ := h
  refine ⟨F,hf,hc,?_⟩
  intro v hv
  rcases mem_insert.mp hv with rfl|h'
  · exact g.walk_self _ _
  · exact hw _ h'

theorem rooted.fuse (h1 : g.rooted N x S a) (h2 : g.rooted N y T b) (hy : y ∈ S) :
    g.rooted N x (S ∪ T) (a+b) := by
  obtain ⟨F,hf,hc,h⟩ := h1
  obtain ⟨G,hg,hd,k⟩ := h2
  refine ⟨F ∪ G,union_subset hf hg,(g.union_le _ _).trans (add_le_add hc hd),?_⟩
  intro v hv
  rcases mem_union.mp hv with hv'|hv'
  · exact g.lift_walk (h _ hv') subset_union_left
  exact g.walk_trans (g.lift_walk (h _ hy) subset_union_left)
    (g.lift_walk (k _ hv') subset_union_right)

theorem rooted.glue (h1 : g.rooted N x S a) (h2 : g.rooted N x T b) :
    g.rooted N x (S ∪ T) (a+b) :=
  (h1.head.fuse h2 (mem_insert_self _ _)).sub (union_subset_union (subset_insert _ _) (Subset.refl _))

omit [DecidableEq V] in
theorem rooted.via (he : g.StepEdge N i x y) (h : g.rooted N y S c) :
    g.rooted N x S (g.cost i+c) := by
  obtain ⟨F,hf,hc,hw⟩ := h
  refine ⟨{i} ∪ F,union_subset (singleton_subset_iff.mpr he.1) hf,?_,?_⟩
  · exact (g.union_le _ _).trans (add_le_add (by simp [bill]) hc)
  · exact fun v hv => g.walk_trans (g.lift_walk he.path subset_union_left)
      (g.lift_walk (hw v hv) subset_union_right)

omit [DecidableEq V] in
theorem rooted.price (h : g.rooted N x S c) : 0 ≤ c := by
  obtain ⟨F,_,hc,_⟩ := h
  exact (g.bill_nn _).trans hc

omit [DecidableEq V] in
theorem rooted.move (h : g.rooted N x S c) (hy : y ∈ S) : g.rooted N y S c := by
  obtain ⟨F,hf,hc,hw⟩ := h
  exact ⟨F,hf,hc,fun _ hv => g.walk_trans (g.walk_symm (hw _ hy)) (hw _ hv)⟩

theorem RootCode.real (h : g.RootCode N x S c) : g.rooted N x S c := by
  induction h with
  | @spot v S h => exact (rooted.empty g N v).head.sub (by simpa using h)
  | lift he _ ih => exact rooted.via he ih
  | fork _ _ _ ih ik => exact ih.glue ik

omit [DecidableEq E] in
theorem RootCode.restrict (h : g.RootCode N x S c) (ht : T ⊆ S) : g.RootCode N x T c := by
  induction h generalizing T with
  | spot h => exact .spot (ht.trans h)
  | lift he _ ih => exact .lift he (ih ht)
  | @fork x A B a b _ _ hdis ih ik =>
    have h' : T ∩ A ∪ T ∩ B = T := by rw [← inter_union_distrib_left,inter_eq_left.mpr ht]
    rw [← h']
    exact .fork (ih inter_subset_right) (ik inter_subset_right)
      (hdis.mono inter_subset_right inter_subset_right)

end
end R67.Net
