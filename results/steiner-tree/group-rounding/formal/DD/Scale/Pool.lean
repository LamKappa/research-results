import DD.Scale.Classes
/-! Nested physical edge pools. A segment between old terminals need
not be chosen canonically. It is enough to keep edges for which both
endpoints have a nearby terminal in the same class. -/
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]

def covered (G : Network V E) (c : E → ℝ) (F : Finset E) (a : ℝ)
    (T : Finset V) (v : V) :=
  ∃ u ∈ T, Close G c F u v (a/2)

def slice (G : Network V E) (c : E → ℝ) (F : Finset E) (a : ℝ) (T : Finset V) : Finset E := by
  classical
  exact F.filter fun i =>
    covered G c F a T (G.ends i).1 ∧ covered G c F a T (G.ends i).2

def pool (G : Network V E) (c : E → ℝ) (F : Finset E) (a : ℝ) (T : Finset V) (f : V → V) :=
  (T.image f).biUnion (fun b => slice G c F a (bucket T f b))

def occupied (G : Network V E) (c : E → ℝ) (F : Finset E) (a : ℝ) (T : Finset V) (f : V → V) :=
  bill c (pool G c F a T f)

variable {G : Network V E} {c : E → ℝ} {F H : Finset E} {a b : ℝ}
    {T U : Finset V} {f g : V → V} {x y u v : V} {i : E}

omit [DecidableEq V] in
theorem sliced :
    i ∈ slice G c F a T ↔ i ∈ F ∧ covered G c F a T (G.ends i).1 ∧
      covered G c F a T (G.ends i).2 := by
  classical
  exact mem_filter

omit [DecidableEq V] in
theorem tagged (e : G.ends i = (u,v) ∨ G.ends i = (v,u)) :
    i ∈ slice G c F a T ↔ i ∈ F ∧ covered G c F a T u ∧ covered G c F a T v := by
  rw [sliced];rcases e with p|p <;> simp [p,and_comm]

theorem paid_sub (G : Network V E) (c : E → ℝ) (F : Finset E) (a : ℝ)
    (T : Finset V) (f : V → V) : pool G c F a T f ⊆ F := by
  intro i h
  obtain ⟨_,_,r⟩ := mem_biUnion.mp h
  exact (sliced.mp r).1

theorem reuse (hf : Level G c T H a f) (hg : Level G c T H b g) (le : a ≤ b) :
    pool G c F a T f ⊆ pool G c F b T g := by
  intro i h
  obtain ⟨z,m,u⟩ := mem_biUnion.mp h
  have move (v : V) (e : covered G c F a (bucket T f z) v) :
      covered G c F b (bucket T g (g z)) v := by
    obtain ⟨y,r,s⟩ := e
    have f1 := inside.mp r
    have eq : g y = g z := by rw [←f1.2,hf.desc hg (Subset.refl _) le]
    exact ⟨y,inside.mpr ⟨f1.1,eq⟩,s.relax (by linarith)⟩
  obtain ⟨p,q,r⟩ := sliced.mp u
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem g (hf.class_sub m),
    sliced.mpr ⟨p,move _ q,move _ r⟩⟩

theorem uniq (p : ∀ i, 0 ≤ c i) (k : Level G c T H a f) (s : F ⊆ H)
    (nx : covered G c F a (bucket T f x) v) (ny : covered G c F a (bucket T f y) v) :
    x = y := by
  obtain ⟨i,hi,pi⟩ := nx
  obtain ⟨j,hj,pj⟩ := ny
  obtain ⟨u,g⟩ := inside.mp hi
  obtain ⟨w,q⟩ := inside.mp hj
  exact g.symm.trans ((k.short _ u _ w (((pi.join pj.flip p).within s).relax
    (by linarith))).trans q)

theorem disjoint_slices (p : ∀ i, 0 ≤ c i) (k : Level G c T H a f) (s : F ⊆ H) :
    (T.image f : Set V).PairwiseDisjoint (fun x => slice G c F a (bucket T f x)) := by
  intro x _ y _ ne
  exact disjoint_left.mpr fun _ i j => ne (uniq p k s (sliced.mp i).2.1 (sliced.mp j).2.1)

theorem difference_sum (p : ∀ i, 0 ≤ c i) (k : Level G c T H a f)
    (m : Level G c T H b g) (s : F ⊆ H) (le : a ≤ b) :
    ∑ x ∈ T.image g, bill c (slice G c F b (bucket T g x) \ pool G c F a T f) =
      occupied G c F b T g - occupied G c F a T f := by
  have ns := disjoint_slices p m s
  have ds : (T.image g : Set V).PairwiseDisjoint
      (fun x => slice G c F b (bucket T g x) \ pool G c F a T f) :=
    fun x hx y hy n => Disjoint.mono sdiff_subset sdiff_subset (ns hx hy n)
  have eq : (T.image g).biUnion (fun x => slice G c F b (bucket T g x) \ pool G c F a T f) =
      pool G c F b T g \ pool G c F a T f := by
    ext e;simp only [mem_biUnion,mem_sdiff,pool];aesop
  unfold occupied bill
  rw [←sum_biUnion ds,eq]
  exact eq_sub_of_add_eq (sum_sdiff (reuse k m le))
end
end DD.Scale
