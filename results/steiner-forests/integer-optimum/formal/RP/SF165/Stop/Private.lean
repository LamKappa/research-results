import RP.SF167.Trial
import RP.SF167.PathMask

/-! Work on a private copy of the new tree. Only actual old contacts
are identified. This graph is used just in the insertion proof. -/

namespace R65.Stop.NetCost
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v : V} {p q : V → ℚ} {a b t : ℚ}

variable {P G J : Finset E} {u z a₀ b₀ : V} {e : E}

/-- Old connections at already processed marked points M. -/
def ties (g : Net V E D) (H : Finset E) (M : Finset V) :=
  (M ×ˢ M).filter fun v => g.walk H v.1 v.2

def link (g : Net V E D) (H F : Finset E) (M : Finset V) :=
  F.disjSum (ties g H M)

omit [Fintype V] [DecidableEq V] in
theorem tied : Sum.inr (x,y) ∈ link g H F M ↔ x ∈ M ∧ y ∈ M ∧ g.walk H x y := by
  rw [link,inr_mem_disjSum,ties,mem_filter,mem_product,and_assoc]

omit [Fintype V] in
theorem given (g : Net V E D) (H : Finset E) (M : Finset V) (hw : g.walk F x y) :
    g.overlay.walk (link g H F M) x y := by
  apply g.overlay.walk_iff_cut.mpr
  exact fun _ h => g.walk_const hw (fun _ hi => h _ (inl_mem_disjSum.mpr hi))

omit [Fintype V] in
theorem paid (hx : x ∈ M) (hy : y ∈ M) (hw : g.walk H x y) (F : Finset E) :
    g.overlay.walk (link g H F M) x y :=
  g.overlay.walk_edge (tied.mpr ⟨hx,hy,hw⟩)

omit [Fintype V] in
theorem link_sound (hw : g.overlay.walk (link g H F M) x y) :
    g.walk (H ∪ F) x y := by
  apply g.walk_iff_cut.mpr
  intro l hl
  obtain ⟨hH,hF⟩ := g.closed_union.mp hl
  apply g.overlay.walk_const hw
  rintro (i|⟨u,v⟩) he
  · exact hF _ (inl_mem_disjSum.mp he)
  exact g.walk_const (tied.mp he).2.2 hH

omit [Fintype V] [DecidableEq V] in
theorem link_mono (g : Net V E D) (H : Finset E) (hf : F ⊆ R) (hm : M ⊆ S) :
    link g H F M ⊆ link g H R S := by
  rintro (i|⟨u,v⟩) he
  · exact inl_mem_disjSum.mpr (hf (inl_mem_disjSum.mp he))
  obtain ⟨hu,hv,hw⟩ := tied.mp he
  exact tied.mpr ⟨hm hu,hm hv,hw⟩

def outside (g : Net V E D) (F : Finset E) (x : V) :=
  F.filter fun e => ¬g.walk F x (g.ends e).1

/-- A path from x to a previously processed terminal z either reaches z
in its real piece, or crosses out through a previously processed terminal
of that piece. The remaining walk uses none of its interior physical IDs. -/
theorem first_old (hz : z ∈ M) (hxz : g.overlay.walk (link g H F M) x z) :
    ∃ y ∈ M, g.walk F x y ∧
      g.overlay.walk (link g H (outside g F x) M) y z := by
  let W := link g H (outside g F x) M
  by_contra! hn
  let l (v) := if g.walk F x v then (0:Bit) else tag (g.overlay.block W z) v
  have htag (v) (hv : v ∈ M) : l v = tag (g.overlay.block W z) v := by
    unfold l
    split
    next hw =>
      have h' : v ∉ g.overlay.block W z := fun he => hn v hv hw (g.overlay.in_block.mp he)
      simp [tag,h']
    rfl
  have hc : g.overlay.closed (link g H F M) l := by
    rintro (e|⟨u,v⟩) he
    · have hi := inl_mem_disjSum.mp he
      have hw := g.walk_edge hi
      have hm : g.walk F x (g.ends e).1 ↔ g.walk F x (g.ends e).2 :=
        ⟨fun h => g.walk_trans h hw,fun h => g.walk_trans h (g.walk_symm hw)⟩
      change l (g.ends e).1 = l (g.ends e).2
      by_cases h1 : g.walk F x (g.ends e).1
      · simp [l,h1,hm.mp h1]
      rw [show l (g.ends e).1 = _ from ite_eq_right h1,
        show l (g.ends e).2 = _ from ite_eq_right (mt hm.mpr h1)]
      exact g.overlay.const_part (g.overlay.mem_parts W z) _
        (inl_mem_disjSum.mpr (mem_filter.mpr ⟨hi,h1⟩))
    obtain ⟨hu,hv,hw⟩ := tied.mp he
    change l u = l v
    rw [htag _ hu,htag _ hv]
    exact g.overlay.walk_const (paid hu hv hw _) (g.overlay.const_part (g.overlay.mem_parts W z))
  have h := g.overlay.walk_const hxz hc
  rw [htag _ hz] at h
  simp [l,g.walk_self,tag,g.overlay.block_self] at h

end
end R65.Stop.NetCost
