import RP.SF167.Blocks
import RP.SF167.StablePrices
/-! Fundamental cuts with their *actual* shores. Their laminarity follows from
the identity for the product of two normalized binary potentials. -/
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}


omit [Fintype V] in
theorem tagged : tag U x = tag U y ↔ (x ∈ U ↔ y ∈ U) := by
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [tag,hx,hy]

def face (F : Finset E) (a : V) (i : E) := g.block F a \ g.block (F.erase i) a
theorem in_face : x ∈ g.face F a i ↔ g.walk F x a ∧ ¬g.walk (F.erase i) x a := by
  simp [face,in_block]

theorem not_face (F : Finset E) (a : V) (i : E) : a ∉ g.face F a i := by
  simp [in_face,walk_self]

omit [DecidableEq V] [Fintype V] in
theorem block_restrict (h : g.walk F x y) (a : V) :
    g.walk F x a ↔ g.walk F y a :=
  ⟨fun k => g.walk_trans (g.walk_symm h) k,fun k => g.walk_trans h k⟩

theorem face_closed (F : Finset E) (a : V) (i : E) :
    g.closed (F.erase i) (tag (g.face F a i)) := by
  intro j hj
  have h := g.walk_edge hj
  rw [tagged,in_face,in_face,g.block_restrict h,g.block_restrict (g.lift_walk h (erase_subset i F))]

theorem face_jump (hf : g.forest F) (he : i ∈ F) (ha : g.walk F (g.ends i).1 a) :
    g.jump (tag (g.face F a i)) i ≠ 0 := by
  intro hz
  have hc : g.closed F (tag (g.face F a i)) := by
    intro j hj
    rcases eq_or_ne j i with h|h
    · subst j; exact sub_eq_zero.mp hz
    exact g.face_closed _ _ _ _ (mem_erase.mpr ⟨h,hj⟩)
  have h (v : V) (hv : g.walk F v a) : g.walk (F.erase i) v a := by
    by_contra hne
    exact g.not_face F a i ((tagged.mp (g.walk_const hv hc)).mp (g.in_face.mpr ⟨hv,hne⟩))
  exact hf _ he (g.walk_trans (h _ ha) (g.walk_symm (h _ ((g.block_restrict (g.walk_edge he) a).mp ha))))

omit [DecidableEq V] [Fintype V] in
theorem two_jumps {l m : V → Bit} (hl : g.closed (F.erase i) l) (hm : g.closed (F.erase j) m)
    (hij : i ≠ j) (hal : l a = 0) (ham : m a = 0) (hx : g.walk F x a) :
    l x * m x = l x * m (g.ends i).1 + m x * l (g.ends j).1 := by
  let f v := l v*m v - l v*m (g.ends i).1 - m v*l (g.ends j).1
  have hc : g.closed F f := by
    intro k hk
    dsimp only [f]
    by_cases hk' : k=i
    · subst k
      rw [← hm _ (mem_erase.mpr ⟨hij,hk⟩)]
      ring
    by_cases hk'' : k=j
    · subst k
      rw [← hl _ (mem_erase.mpr ⟨hij.symm,hk⟩)]
      ring
    rw [hl _ (mem_erase.mpr ⟨hk',hk⟩),hm _ (mem_erase.mpr ⟨hk'',hk⟩)]
  have hh := g.walk_const hx hc
  simp only [f,hal,ham,zero_mul,sub_zero] at hh
  rw [sub_eq_iff_eq_add.mp (sub_eq_zero.mp hh),add_comm]

theorem face_nested (F : Finset E) (a : V) : Split.Nested (g.face F a) F := by
  intro i _ j _
  by_cases hij : i=j
  · exact Or.inl (hij ▸ Subset.refl _)
  by_cases h1 : g.face F a i ⊆ g.face F a j
  · exact Or.inl h1
  by_cases h2 : g.face F a j ⊆ g.face F a i
  · exact Or.inr (.inl h2)
  have hall (v : V) (hv : g.walk F v a) := g.two_jumps
    (g.face_closed F a i) (g.face_closed F a j) hij
    (by simp [tag,g.not_face]) (by simp [tag,g.not_face]) hv
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h1
  obtain ⟨y,hy,hy'⟩ := not_subset.mp h2
  have he := hall _ (g.in_face.mp hx).1
  have he' := hall _ (g.in_face.mp hy).1
  simp only [tag,hx,hx',hy,hy',ite_true,ite_false,mul_zero,zero_mul,one_mul,add_zero,
    zero_add] at he he'
  refine Or.inr (.inr (disjoint_left.mpr ?_))
  intro z hz hz'
  have he'' := hall _ (g.in_face.mp hz).1
  simp only [tag,hz,hz',ite_true,← he,← he',one_mul,add_zero] at he''
  exact one_ne_zero he''

end
end R67.Net
