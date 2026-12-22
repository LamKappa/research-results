import RP.SF167.MappedIncidence
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}

variable {X : Type} [DecidableEq X] [Fintype X] {φ : V → X} {B₀ : Finset X}


omit [Fintype V] [DecidableEq V] in
theorem mapped_walk (φ : V → X) (hw : g.walk H x y) (ht : H ⊆ T ∪ Q)
    (hc : ∀ e ∈ Q, φ (g.ends e).1=φ (g.ends e).2) :
    (g.relabel φ).walk T (φ x) (φ y) := by
  apply (g.relabel φ).walk_iff_cut.mpr
  intro l hl
  apply g.walk_const hw (l:=l ∘ φ)
  intro i hi
  rcases mem_union.mp (ht hi) with he|he
  · exact hl _ he
  exact congrArg l (hc i he)

omit [Fintype V] in
theorem label_back (hl : g.closed T l) (hx : x ∈ U) (hy : y ∈ U)
    (h : ∀ x ∈ g.vertices T ∪ U, ∀ y ∈ g.vertices T ∪ U, φ x=φ y → l x=l y)
    (hw : (g.relabel φ).walk T (φ x) (φ y)) : l x=l y := by
  let m : X → Bit := fun a => if ∃ v ∈ g.vertices T ∪ U, φ v=a ∧ l v≠0 then 1 else 0
  have he (v) (hv : v ∈ g.vertices T ∪ U) : m (φ v)=l v := by
    unfold m
    split
    next hs =>
      obtain ⟨w,hw,he,hn⟩ := hs
      exact ((bit_cases _).resolve_left hn).symm.trans (h _ hw _ hv he)
    next hn => exact (by symm;by_contra h0;exact hn ⟨v,hv,rfl,h0⟩)
  have hm : (g.relabel φ).closed T m := by
    intro i hi
    obtain ⟨h1,h2⟩ := g.vertices_pair hi
    exact (he _ (mem_union_left _ h1)).trans ((hl i hi).trans (he _ (mem_union_left _ h2)).symm)
  exact (he _ (mem_union_right _ hx)).symm.trans
    (((g.relabel φ).walk_const hw hm).trans (he _ (mem_union_right _ hy)))

/-- Exact marked connectivity on a single test coloring.
This formulation also applies to an abstract graph of endpoint tasks. -/
def agrees (T : Finset E) (U : Finset V) (l : V → Bit) :=
  ∀ x ∈ U, ∀ y ∈ U, g.walk T x y → l x=l y

omit [Fintype V] [DecidableEq V] in
theorem extend_preserved (hp : g.agrees T U l) :
    ∃ m, g.closed T m ∧ ∀ v ∈ U, m v = l v := by
  let m : V → Bit := fun x => if ∃ v ∈ U, g.walk T x v ∧ l v ≠ 0 then 1 else 0
  refine ⟨m,?_,?_⟩
  · intro i hi
    have h1 := g.block_restrict (g.walk_edge hi)
    simp only [m,h1]
  intro x hx
  unfold m
  split
  next hs =>
    obtain ⟨v,hv,hw,hn⟩ := hs
    exact ((bit_cases _).resolve_left hn).symm.trans (hp v hv x hx (g.walk_symm hw))
  next hn => exact (by symm;by_contra h0;exact hn ⟨_,hx,g.walk_self _ _,h0⟩)

omit [Fintype V] in
theorem mapped_repair (hp : g.agrees T (U ∪ B) l)
    (h : ∀ x ∈ g.vertices T ∪ U, ∀ y ∈ g.vertices T ∪ U, φ x=φ y →
        x=y ∨ x ∈ B ∧ y ∈ B ∧ l x=l y)
    (hx : x ∈ U) (hy : y ∈ U)
    (hw : (g.relabel φ).walk T (φ x) (φ y)) : l x=l y := by
  obtain ⟨m,hc,hm⟩ := g.extend_preserved hp
  rw [← hm x (mem_union_left _ hx),← hm y (mem_union_left _ hy)]
  refine g.label_back hc hx hy ?_ hw
  intro u hu v hv he
  rcases h u hu v hv he with rfl|⟨h1,h2,h3⟩
  · rfl
  rw [hm _ (mem_union_right _ h1),hm _ (mem_union_right _ h2)]
  exact h3


end
end R67.Net
