import RP.SF85.Oriented
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}


omit [DecidableEq V] [Fintype V] in
theorem path_delete (hf : g.forest F) (hx : g.walk F a x) (hy : g.walk F a y)
    (hs : g.path F a x ⊆ g.path F a y) :
    g.path F x y = g.path F a y \ g.path F a x := by
  have hxy := g.walk_trans (g.walk_symm hx) hy
  ext i
  by_cases hi : i ∈ F
  · obtain ⟨l,hc,hj⟩ := g.forest_test hf hi
    have h1 := ne_zero_of_eq_one hj
    rw [mem_sdiff,g.test_path hf hxy hc h1,g.test_path hf hx hc h1,g.test_path hf hy hc h1]
    have himp : l a ≠ l x → l a ≠ l y := fun h =>
      (g.test_path hf hy hc h1).mp (hs ((g.test_path hf hx hc h1).mpr h))
    rcases bit_cases (l a) with ha|ha <;> rcases bit_cases (l x) with hX|hX <;>
      rcases bit_cases (l y) with hY|hY <;> simp_all only [ne_eq,zero_ne_one,
        one_ne_zero,not_false_eq_true,not_true_eq_false] <;> tauto
  · simp [in_path,hi]

def between (F : Finset E) (a x y : V) := g.walk (g.path F a y) a x

omit [Fintype V] [DecidableEq V] in
theorem between_sub (h : g.between F a x y) : g.path F a x ⊆ g.path F a y :=
  g.path_min h (g.path_sub _ _ _)

omit [Fintype V] [DecidableEq V] in
theorem between_walk (h : g.between F a x y) : g.walk F a x :=
  g.lift_walk h (g.path_sub _ _ _)

omit [Fintype V] [DecidableEq V] in
theorem between_end (hf : g.forest F) (hw : g.walk F a y) : g.between F a y y :=
  g.path_walk hf hw
omit [Fintype V] [DecidableEq V] in
theorem between_start (F : Finset E) (a y : V) : g.between F a a y :=
  g.walk_self _ _

omit [Fintype V] [DecidableEq V] in
theorem subset_between (hf : g.forest F) (hx : g.walk F a x)
    (h : g.path F a x ⊆ g.path F a y) : g.between F a x y :=
  g.lift_walk (g.path_walk hf hx) h

omit [Fintype V] [DecidableEq V] in
theorem empty_eq (h : g.walk ∅ x y) : x=y := by
  unfold walk at h
  cases h with
  | refl => rfl
  | snoc _ he =>
    obtain ⟨i,hi,_⟩ := he
    simp [paid] at hi

omit [Fintype V] [DecidableEq V] in
theorem path_inj (hf : g.forest F) (hx : g.walk F a x) (hy : g.walk F a y)
    (he : g.path F a x = g.path F a y) : x=y := by
  have h1 := g.path_walk hf (g.walk_trans (g.walk_symm hx) hy)
  rw [g.path_delete hf hx hy he.subset,he,sdiff_self] at h1
  exact g.empty_eq h1

theorem face_chain (F : Finset E) (a x : V) (i j : E)
    (hi : i ∈ g.path F a x) (hj : j ∈ g.path F a x) (hw : g.walk F a x) :
    g.face F a i ⊆ g.face F a j ∨ g.face F a j ⊆ g.face F a i := by
  have h1 := (g.face_path (g.walk_symm hw)).mpr hi
  have h2 := (g.face_path (g.walk_symm hw)).mpr hj
  rcases g.face_nested F a i (g.path_sub _ _ _ hi) j (g.path_sub _ _ _ hj) with h|h|h
  · exact .inl h
  · exact .inr h
  exact False.elim (disjoint_left.mp h h1 h2)

theorem in_tip (hf : g.forest F) (hi : g.branch F a i) (hj : j ∈ F) :
    j ∈ g.path F a (g.tip F a i) ↔ g.face F a i ⊆ g.face F a j :=
  (g.face_path (g.heel_connected hi).2).symm.trans (g.tip_desc hf hi hj)

theorem in_heel (hf : g.forest F) (hi : g.branch F a i) (hj : j ∈ F) :
    j ∈ g.path F a (g.heel F a i) ↔ g.face F a i ⊂ g.face F a j :=
  (g.face_path (g.heel_connected hi).1).symm.trans (g.heel_desc hf hi hj)

theorem path_tip_sub (hf : g.forest F) (hx : g.walk F a x) (hi : i ∈ g.path F a x) :
    g.path F a (g.tip F a i) ⊆ g.path F a x := by
  intro j hj
  exact (g.face_path (g.walk_symm hx)).mp (((g.in_tip hf (g.path_origin hx hi)
    (g.path_sub _ _ _ hj)).mp hj) ((g.face_path (g.walk_symm hx)).mpr hi))

end
end R85.Net

