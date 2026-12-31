import RP.SF165.Stop.Private

/-! Removing a full channel after adding one real old contact preserves
all previously paid access. This proof uses cuts, including the case
of long walks through other old classes. -/

namespace R65.Stop.NetCost
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v : V} {p q : V → ℚ} {a b t : ℚ}

variable {P G J : Finset E} {u z a₀ b₀ : V} {e : E}

structure Channel (g : Net V E D) (F : Finset E) (S W : Finset V)
    (p : V → ℚ) (x y : V) (a : ℚ) (T : Finset E) : Prop where
  material : T ⊆ g.path F x y
  secure : ∀ v ∈ W, g.walk F x v → g.walk (F \ T) x v ∨ g.walk (F \ T) y v
  prices : ∀ B ⊆ S, g.independent (F \ T) B →
    (∀ v ∈ B, g.walk F x v) → (∀ v ∈ B, ¬g.walk (F \ T) x v) →
    (∀ v ∈ B, ¬g.walk (F \ T) y v) →
    a + (∑ v ∈ B, p v) ≤ g.bill T

omit [Fintype V] [DecidableEq V] in
theorem restrict_path (hf : g.forest F) (hr : R ⊆ F) (hw : g.walk R x y)
    (ht : g.walk (F \ T) x y) : g.walk (R \ T) x y := by
  apply (g.path_iff hf (g.lift_walk hw hr) (sdiff_subset.trans hr)).mpr
  intro e he
  exact mem_sdiff.mpr ⟨g.path_min hw hr he,(mem_sdiff.mp (g.path_min ht sdiff_subset he)).2⟩

omit [Fintype V] [DecidableEq V] in
theorem bypass (h : T ⊆ g.path F x y) (hr : R ⊆ F) (hw : g.walk R x y) :
    outside g R x ⊆ R \ T := by
  intro i hi
  obtain ⟨hiR,hn⟩ := mem_filter.mp hi
  refine mem_sdiff.mpr ⟨hiR,?_⟩
  intro hiT
  have hne := (g.in_path.mp (h hiT)).2
  have hit : g.walk (R.erase i) x y := by
    apply g.walk_iff_cut.mpr
    intro l hl
    let k v := if g.walk R x v then l v else 0
    have hk : g.closed R k := by
      intro j hj
      have ha := g.walk_edge hj
      have he : g.walk R x (g.ends j).1 ↔ g.walk R x (g.ends j).2 :=
        ⟨fun h' => g.walk_trans h' ha,fun h' => g.walk_trans h' (g.walk_symm ha)⟩
      by_cases hb : g.walk R x (g.ends j).1
      · have hd : j ≠ i := fun hji => hn (hji ▸ hb)
        simp [k,hb,he.mp hb,hl j (mem_erase.mpr ⟨hd,hj⟩)]
      simp [k,hb,mt he.mpr hb]
    simpa [k,g.walk_self,hw] using g.walk_const hw hk
  exact hne (g.lift_walk hit (erase_subset_erase _ hr))

omit [Fintype V] in
theorem layer_path (hf : g.forest F) (hr : R ⊆ F)
    (hw : g.walk R x y) (h : Channel g F S A p x y a T)
    (hxy : g.overlay.walk (link g H (R \ T) B) x y)
    (hu : u ∈ A) (hx : g.walk R x u) :
    g.overlay.walk (link g H (R \ T) B) x u := by
  rcases h.secure u hu (g.lift_walk hx hr) with hh|hh
  · exact given g H B (restrict_path hf hr hx hh)
  exact g.overlay.walk_trans hxy
    (given g H B (restrict_path hf hr (g.walk_trans (g.walk_symm hw) hx) hh))

omit [Fintype V] in
theorem rejoin (hm : M ⊆ B) (hout : outside g R x ⊆ R \ T)
    (ha : ∀ v ∈ M, g.walk R x v → g.overlay.walk (link g H (R \ T) B) x v)
    (hu : g.walk R x u → g.overlay.walk (link g H (R \ T) B) x u)
    (hv : g.walk R x v → g.overlay.walk (link g H (R \ T) B) x v)
    (hw : g.overlay.walk (link g H R M) u v) :
    g.overlay.walk (link g H (R \ T) B) u v := by
  apply g.overlay.walk_iff_cut.mpr
  intro l hl
  let k y := if g.walk R x y then l x else l y
  have eq (y) (hy : g.walk R x y → g.overlay.walk (link g H (R \ T) B) x y) :
      k y = l y := by
    unfold k
    split
    next hh => exact g.overlay.walk_const (hy hh) hl
    rfl
  have hc : g.overlay.closed (link g H R M) k := by
    rintro (e|⟨s,t⟩) he
    · have hi := inl_mem_disjSum.mp he
      have ht := g.walk_edge hi
      have ha' : g.walk R x (g.ends e).1 ↔ g.walk R x (g.ends e).2 :=
        ⟨fun h' => g.walk_trans h' ht,fun h' => g.walk_trans h' (g.walk_symm ht)⟩
      change k (g.ends e).1 = k (g.ends e).2
      by_cases hq : g.walk R x (g.ends e).1
      · simp [k,hq,ha'.mp hq]
      have hne : e ∉ T := by
        by_contra heT
        exact (mem_sdiff.mp (hout (mem_filter.mpr ⟨hi,hq⟩))).2 heT
      have hh : l (g.ends e).1 = l (g.ends e).2 :=
        hl _ (inl_mem_disjSum.mpr (mem_sdiff.mpr ⟨hi,hne⟩))
      simp only [k,ite_eq_right hq,ite_eq_right (mt ha'.mpr hq),hh]
    obtain ⟨hs,ht,hh⟩ := tied.mp he
    change k s = k t
    rw [eq s (ha _ hs),eq t (ha _ ht)]
    exact hl _ (tied.mpr ⟨hm hs,hm ht,hh⟩)
  exact (eq u hu).symm.trans ((g.overlay.walk_const hw hc).trans (eq v hv))

end
end R65.Stop.NetCost
