import RP.SF167.Spine
import RP.SF167.ForestEuler
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}



def SameUse (Q : Finset E) (B : Finset V) (S : Finset E) :=
  ∀ x ∈ B, ∀ y ∈ B, g.walk Q x y → ∀ e ∈ S, ∀ i ∈ S,
    e ∈ g.path Q x y → i ∈ g.path Q x y

def Strait (Q : Finset E) (B : Finset V) (S : Finset E) :=
  S.Nonempty ∧ (∃ x y, g.walk Q x y ∧ S = g.path Q x y) ∧ g.SameUse Q B S

omit [Fintype V] [DecidableEq V] in
theorem replace_path (hf : g.forest Q) (hw : g.walk Q x y) (ha : g.walk Q u v)
    (hs : g.path Q u v ⊆ g.path Q x y) (ht : g.walk T u v) :
    g.walk (Q \ g.path Q u v ∪ T) x y := by
  apply g.walk_iff_cut.mpr
  intro l hl
  obtain ⟨hc,hn⟩ := g.closed_union.mp hl
  apply sub_eq_zero.mp
  have he : (∑ e ∈ g.path Q u v, g.jump l e) = 0 :=
    (g.path_formula hf ha l).symm.trans (sub_eq_zero.mpr (g.walk_const ht hn))
  rw [g.path_formula hf hw,← he]
  symm
  apply sum_subset hs
  intro i hi hn'
  exact sub_eq_zero.mpr (hc _ (mem_sdiff.mpr ⟨g.path_sub _ _ _ hi,hn'⟩))

omit [Fintype V] [DecidableEq V] in
theorem sameuse_switch (hf : g.forest Q) (hs : g.SameUse Q B M)
    (hx : x ∈ B) (hy : y ∈ B) (hw : g.walk Q x y) (ha : g.walk Q u v)
    (hp : g.path Q u v ⊆ M) (ht : g.walk T u v) :
    g.walk (Q \ g.path Q u v ∪ T) x y := by
  by_cases hd : Disjoint (g.path Q x y) (g.path Q u v)
  · apply g.lift_walk (g.path_walk hf hw)
    exact fun i hi => mem_union_left _ (mem_sdiff.mpr ⟨g.path_sub _ _ _ hi,
      disjoint_left.mp hd hi⟩)
  obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp hd
  exact g.replace_path hf hw ha (fun i hi => hs _ hx _ hy hw _ (hp he') _ (hp hi) he) ht


end
end R67.Net
