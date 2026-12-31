import RP.SF165.Stop.AtLayer
import RP.SF167.Arms

/-! Each branch outside an owner attaches at one point. Transporting
that point through a deletion in this owner never spends an edge from
the deleted set. -/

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

def touches (g : Net V E D) (F K : Finset E) (U : Finset V) (x : V) :=
  ∃ v ∈ U, g.walk (F ∪ K) x v

def peg (g : Net V E D) (F K : Finset E) (U : Finset V) (x : V) :=
  if h : ∃ v ∈ U, g.walk (external g F K U) x v then Classical.choose h else x

theorem access (_hu : U ∈ g.parts F) (hx : touches g F K U x) :
    peg g F K U x ∈ U ∧ g.walk (external g F K U) x (peg g F K U x) := by
  have hh : ∃ v ∈ U, g.walk (external g F K U) x v := by
    by_contra! hn
    let B := g.block (external g F K U) x
    have h0 (v) (hv : v ∈ U) : v ∉ B := fun he => hn _ hv (g.walk_symm (g.in_block.mp he))
    have h1 : g.closed (F ∪ K) (tag B) := by
      intro e he
      by_cases hi : e ∈ g.partEdges F F U
      · obtain ⟨h₁,h₂⟩ := g.owners (Subset.refl _) hi
        simp [tag,h0 _ h₁,h0 _ h₂]
      apply g.const_part (g.mem_parts _ _)
      exact (mem_union.mp he).elim
        (fun hf => mem_union_left _ (mem_sdiff.mpr ⟨hf,hi⟩)) (mem_union_right _)
    obtain ⟨v,hv,hw⟩ := hx
    exact h0 _ hv ((tagged.mp (g.walk_const hw h1)).mp (g.block_self _ _))
  rw [peg,dite_eq_left hh]
  exact Classical.choose_spec hh

theorem external_sub (g : Net V E D) (F K : Finset E) (U : Finset V) :
    external g F K U ⊆ F ∪ K := union_subset_union sdiff_subset (Subset.refl _)

theorem projection_charge (hx : touches g F K U x) (hu : U ∈ g.parts F)
    (ha : t ≤ p x) (hm : t ≤ peak p U) (a : Finset V → Crown V) :
    t ≤ analysis g F K p a U (peg g F K U x) := by
  have he := (access hu hx).2
  exact (le_min hm (ha.trans (le_peak _ (g.in_block.mpr he)))).trans (le_max_left ..)

variable (h : Field g N F K p rank a t o w m)
include h

theorem outside_sub (ht : T ⊆ g.partEdges F F U) :
    external g F K U ⊆ (F ∪ K) \ T := by
  intro e he
  refine mem_sdiff.mpr ⟨external_sub _ _ _ _ he,?_⟩
  intro hh
  rcases mem_union.mp he with hr|hk
  · exact (mem_sdiff.mp hr).2 (ht hh)
  exact disjoint_left.mp h.separate (g.owned_sub _ _ _ (ht hh)) hk

theorem outside_eq (hu : U ∈ g.parts F) (hx : x ∈ U) (hy : y ∈ U)
    (hw : g.walk (external g F K U) x y) : x=y := by
  have hh := Rank.common h.forest ((g.owned_sub _ _ _).trans subset_union_left)
    (external_sub g F K U) (g.owned_joins hu _ hx _ hy) hw
  have he : g.partEdges F F U ∩ external g F K U = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    have hs := outside_sub h (U:=U) (Subset.refl _) h₂
    exact (mem_sdiff.mp hs).2 h₁
  rw [he] at hh
  have hx' := g.walk_const hh (l:=tag {x}) (by simp [Net.closed])
  exact (mem_singleton.mp ((tagged.mp hx').mp (mem_singleton_self _))).symm

theorem peg_drop (hu : U ∈ g.parts F) (hx : touches g F K U x) (ht : T ⊆ g.partEdges F F U) :
    g.walk ((F ∪ K) \ T) x (peg g F K U x) :=
  g.lift_walk (access hu hx).2 (outside_sub h ht)

theorem within_drop (hu : U ∈ g.parts F) (hx : x ∈ U) (hy : y ∈ U)
    (hw : g.walk ((F ∪ K) \ T) x y) : g.walk (g.partEdges F F U \ T) x y := by
  apply g.lift_walk (Rank.common h.forest
    ((g.owned_sub _ _ _).trans subset_union_left) sdiff_subset (g.owned_joins hu _ hx _ hy) hw)
  exact fun _ hi => mem_sdiff.mpr ⟨(mem_inter.mp hi).1,(mem_sdiff.mp (mem_inter.mp hi).2).2⟩

theorem projected_same (hu : U ∈ g.parts F) (hx : touches g F K U x) (hy : touches g F K U y)
    (ht : T ⊆ g.partEdges F F U) :
    g.walk ((F ∪ K) \ T) x y ↔
    Same (sheet g F K p a w m U).side T (peg g F K U x) (peg g F K U y) := by
  have h₁ := peg_drop h hu hx ht
  have h₂ := peg_drop h hu hy ht
  have hp := (access hu hx).1
  have hq := (access hu hy).1
  rw [← (h.frozen hu).read ht hp hq]
  constructor
  · intro hh
    exact within_drop h hu hp hq (g.walk_trans (g.walk_symm h₁) (g.walk_trans hh h₂))
  intro hh
  exact g.walk_trans h₁ (g.walk_trans (g.lift_walk hh
    (sdiff_subset_sdiff ((g.owned_sub _ _ _).trans subset_union_left) (Subset.refl _)))
    (g.walk_symm h₂))

end Layer

end
end R65.Stop
