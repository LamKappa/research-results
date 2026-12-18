import RP.SF85.PortOrder
/-! A comparison at an arbitrary paid prefix is read on a genuine
forest in the original multigraph, with paid IDs still visible. -/
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}


omit [Fintype V] [DecidableEq V] in
theorem forest_sub (hf : g.forest F) (hq : Q ⊆ F) : g.forest Q := by
  intro i hi hw
  exact hf i (hq hi) (g.lift_walk hw (fun _ hj =>
    mem_erase.mpr ⟨(mem_erase.mp hj).1,hq (mem_erase.mp hj).2⟩))

omit [Fintype V] [DecidableEq V] in
theorem forestify (F : Finset E) :
    ∃ H ⊆ F, g.forest H ∧ ∀ x y, g.walk F x y → g.walk H x y := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hf : g.forest F
    · exact ⟨F,Subset.refl _,hf,fun _ _ h => h⟩
    unfold forest at hf
    push Not at hf
    obtain ⟨i,hi,hw⟩ := hf
    obtain ⟨H,hs,hf',hh⟩ := ih _ (erase_ssubset hi)
    exact ⟨H,hs.trans (erase_subset _ _),hf',fun _ _ h => hh _ _ (g.bypass hw h)⟩

structure Wood (P F H : Finset E) : Prop where
  acyclic : g.forest H
  sub : H ⊆ P ∪ F
  all : ∀ x y, g.walk (P ∪ F) x y → g.walk H x y
  unpaid : H \ P = F

omit [Fintype V] [DecidableEq V] in
theorem wood_of_minimal (hf : g.Minimal P F) : ∃ H, g.Wood P F H := by
  obtain ⟨H,hs,h1,h2⟩ := g.forestify (P ∪ F)
  refine ⟨H,h1,hs,h2,Subset.antisymm ?_ ?_⟩
  · intro i hi
    obtain ⟨h3,h4⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (hs h3)).resolve_left h4
  · intro i hi
    have hm : i ∈ H := by
      by_contra hn
      apply hf.necessary _ hi
      have hc : g.serves H := fun d => h2 _ _ (hf.serves d)
      apply g.lift_serves hc
      intro j hj
      rcases mem_union.mp (hs hj) with hp|hF
      · exact mem_union_left _ hp
      · exact mem_union_right _ (mem_erase.mpr ⟨fun eq => hn (eq ▸ hj),hF⟩)
    exact mem_sdiff.mpr ⟨hm,disjoint_right.mp (g.disjoint_minimal hf) hi⟩

omit [Fintype V] [DecidableEq V] in
theorem forest_test (hf : g.forest F) (he : i ∈ F) :
    ∃ l, g.closed (F.erase i) l ∧ g.jump l i = 1 := by
  have hn := hf _ he
  rw [walk_iff_cut] at hn
  push Not at hn
  obtain ⟨l,hl,hd⟩ := hn
  exact ⟨l,hl,(bit_cases _).resolve_left (sub_ne_zero.mpr hd)⟩

def path (F : Finset E) (x y : V) :=
  F.filter fun e => ¬g.walk (F.erase e) x y

omit [DecidableEq V] [Fintype V] in
theorem in_path : i ∈ g.path F x y ↔ i ∈ F ∧ ¬g.walk (F.erase i) x y := mem_filter
omit [DecidableEq V] [Fintype V] in
theorem path_sub (F : Finset E) (x y : V) : g.path F x y ⊆ F :=
  filter_subset _ _
omit [DecidableEq V] [Fintype V] in
theorem path_symm (F : Finset E) (x y : V) : g.path F x y = g.path F y x := by
  ext i
  rw [in_path,in_path]
  exact and_congr_right fun _ => not_congr ⟨g.walk_symm,g.walk_symm⟩
omit [DecidableEq V] [Fintype V] in
theorem path_min (h : g.walk Q x y) (hq : Q ⊆ F) : g.path F x y ⊆ Q := by
  intro i hi
  obtain ⟨_,hn⟩ := g.in_path.mp hi
  by_contra h'
  exact hn (g.lift_walk h (fun j hj => mem_erase.mpr ⟨fun eq => h' (eq ▸ hj),hq hj⟩))
omit [DecidableEq V] [Fintype V] in
theorem path_triangle (F : Finset E) (x y z : V) :
    g.path F x z ⊆ g.path F x y ∪ g.path F y z := by
  intro i hi
  obtain ⟨he,hn⟩ := g.in_path.mp hi
  by_cases hw : g.walk (F.erase i) x y
  · exact mem_union_right _ (g.in_path.mpr ⟨he,fun h => hn (g.walk_trans hw h)⟩)
  · exact mem_union_left _ (g.in_path.mpr ⟨he,hw⟩)

end
end R85.Net

