import RP.SF165.Stop.Projection
import RP.SF165.Stop.Shelter

/-! A raised port without its own true current prize sees a second live
owner along cheap virtual links and dead real pieces alone. A first
expensive link would already have had a true live endpoint. -/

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

def inactive (g : Net V E D) (F : Finset E) (p : V → ℚ) (m : Mesh) (n : ℕ) :=
  F.filter fun e => peak p (g.block F (g.ends e).1) ≤ m.time n

def through (g : Net V E D) (F K : Finset E) (p : V → ℚ) (m : Mesh) (n : ℕ) :=
  inactive g F p m n ∪ present g K m n

def ports (g : Net V E D) (F K : Finset E) (p : V → ℚ) (m : Mesh) (n : ℕ) :=
  univ.filter fun x => m.time n < port g F K p (g.block F x) x

theorem live_ports (g : Net V E D) (F K : Finset E) (p : V → ℚ) (m : Mesh) (n : ℕ) :
    liveAt p m n ⊆ ports g F K p m n := by
  intro v hv
  have hh := now.mp hv
  exact mem_filter.mpr ⟨mem_univ _,lt_min (hh.trans_le (le_peak _ (g.block_self _ _)))
    (hh.trans_le (le_peak _ (g.block_self _ _)))⟩

theorem through_ext (g : Net V E D) (F K : Finset E) (hn : m.time n < peak p U) :
    through g F K p m n ⊆ external g F K U := by
  apply union_subset_union _ (present_sub ..)
  intro i hi
  obtain ⟨hh,he⟩ := mem_filter.mp hi
  exact mem_sdiff.mpr ⟨hh,fun hf => hn.not_ge ((mem_filter.mp hf).2 ▸ he)⟩

theorem cross_bound (g : Net V E D) (F K : Finset E)
    (_hu : U ∈ g.parts F) (hs : W ∈ g.parts F) (hne : U ≠ W)
    (_hx : x ∈ U) (hy : y ∈ W) (hw : g.walk (external g F K U) x y)
    (hW : t ≤ peak p W) (hU : t ≤ peak p U) (hp : ∀ v, 0 ≤ p v) :
    t ≤ port g F K p U x := by
  obtain ⟨z,hz,he⟩ := peak_owner hp (g.nonempty_part hs)
  have hl : g.partEdges F F W ⊆ external g F K U := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact mem_union_left _ (mem_sdiff.mpr ⟨h₁,fun hu' =>
      hne ((mem_filter.mp hu').2.symm.trans h₂)⟩)
  have hzy := g.lift_walk (g.owned_joins hs z hz y hy) hl
  exact le_min hU (hW.trans (he.symm.trans_le
    (le_peak _ (g.in_block.mpr (g.walk_trans hzy (g.walk_symm hw))))))

variable (h : Field g N F K p rank a t o w m)
include h

theorem through_pool (n : ℕ) :
    through g F K p m n ⊆ pool g F K p a w m n := by
  apply union_subset_union _ (Subset.refl _)
  intro i hi
  obtain ⟨hf,hm⟩ := mem_filter.mp hi
  exact dead h (g.mem_parts _ _) hm (mem_filter.mpr ⟨hf,rfl⟩)

theorem next_owner (hu : U ∈ g.parts F) (hx : x ∈ U)
    (h₀ : p x ≤ m.time n) (h₁ : m.time n < port g F K p U x) :
    ∃ y, g.block F y ≠ U ∧ m.time n < peak p (g.block F y) ∧
      g.walk (through g F K p m n) x y := by
  let H := through g F K p m n
  let X := g.block H x
  have hb := (lt_min_iff.mp h₁).1
  have hsub := through_ext g F K hb
  by_contra hn
  have outer (v) (hv : v ∈ X) (hne : g.block F v ≠ U) :
      peak p (g.block F v) ≤ m.time n :=
    le_of_not_gt fun h' => hn ⟨v,hne,h',g.walk_symm (g.in_block.mp hv)⟩
  have hl (v) (hv : v ∈ X) : p v ≤ m.time n := by
    by_cases hv' : g.block F v = U
    · have hh : v ∈ U := (g.eq_of_in_part hu _).mpr hv'.symm
      exact (congrArg p (outside_eq h hu hh hx (g.lift_walk (g.in_block.mp hv) hsub))).trans_le h₀
    exact (le_peak p (g.block_self F v)).trans (outer _ hv hv')
  have hreal (e) (he : e ∈ F \ g.partEdges F F U)
      (hh : (g.ends e).1 ∈ X ∨ (g.ends e).2 ∈ X) : e ∈ H := by
    obtain ⟨hf,hn⟩ := mem_sdiff.mp he
    have hne : g.block F (g.ends e).1 ≠ U := fun h' => hn (mem_filter.mpr ⟨hf,h'⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨hf,?_⟩)
    rcases hh with h'|h'
    · exact outer _ h' hne
    have hh' := g.block_eq.mpr (g.walk_edge hf)
    rw [hh']
    exact outer _ h' (fun h => hne (hh'.trans h))
  have hvirt (e) (he : e ∈ K) (hh : (g.ends e).1 ∈ X ∨ (g.ends e).2 ∈ X) : e ∈ H := by
    have hb' : g.cost e ≤ m.time n := hh.elim
      (fun hv => (h.sides _ he).1.trans (hl _ hv))
      (fun hv => (h.sides _ he).2.trans (hl _ hv))
    exact mem_union_right _ (mem_filter.mpr ⟨he,hb'.trans_lt (m.rising (Nat.lt_succ_self _))⟩)
  have closed : g.closed (external g F K U) (tag X) := by
    intro i hi
    by_cases he : (g.ends i).1 ∈ X ∨ (g.ends i).2 ∈ X
    · exact g.const_part (g.mem_parts _ _) i
        ((mem_union.mp hi).elim (fun h' => hreal i h' he) (fun h' => hvirt i h' he))
    push Not at he
    simp [tag,he.1,he.2]
  apply (lt_min_iff.mp h₁).2.not_ge
  exact peak_le (m.nonnegative n) fun v hv =>
    hl v ((tagged.mp (g.walk_const (g.in_block.mp hv) closed)).mpr (g.block_self _ _))

end Layer

end
end R65.Stop
