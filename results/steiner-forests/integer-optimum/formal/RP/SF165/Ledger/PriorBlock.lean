import RP.SF167.RowsEarly

/-! A new nonempty projected signature at a later block uses at least
two earlier occupied blocks. Counting all positive time instants once
bounds the entire public vocabulary, including very short appearances. -/
namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {U W J C : Finset V} {i j : Mask D} {d : D}
    {n b : ℕ} 

namespace Sizes
variable {H : Finset (Finset V)} {A : Finset (Era V E)}

def key (g : Net V E D) (P F : Finset E) (J : Finset V) (U : Finset V) :=
  g.isolate P F J (word g U)
def labels (g : Net V E D) (P F : Finset E) (J : Finset V) (r : Era V E) :=
  (traffic g P F r J).image (key g P F J)
def before (g : Net V E D) (P F : Finset E) (r : Era V E) (J W : Finset V) :=
  (traffic g P F r J).filter (· ⊆ W)

theorem prior (ho : r.old ⊆ q.old) (hw : W ∈ traffic g P F q J) :
    (before g P F r J W).Nonempty := by
  obtain ⟨d,hd,he,ht⟩ := owner_row.mp hw
  obtain ⟨U,hu,hsub⟩ := has_prior ho ht
  exact ⟨U,mem_filter.mpr ⟨owner_row.mpr ⟨d,hd,prior_wait ho he,hu⟩,hsub⟩⟩

theorem keep (ho : r.old ⊆ q.old) (hw : W ∈ traffic g P F q J)
    (hu : U ∈ before g P F r J W) (h1 : (before g P F r J W).card ≤ 1)
    (hd : g.target P F d = J) : (word g U d ≠ 0 ↔ word g W d ≠ 0) := by
  obtain ⟨ha,hs⟩ := mem_filter.mp hu
  have ha' := (mem_filter.mp ha).1
  have hw' := (mem_filter.mp hw).1
  have hw₀ := parent_part hw'
  have h0 (hw : waits g r d) (X) (hh : X ∈ positions g r d) (ht : X ⊆ W) : X=U :=
    card_le_one.mp h1 X (mem_filter.mpr ⟨owner_row.mpr ⟨d,hd,hw,hh⟩,ht⟩) U hu
  constructor
  · intro hx
    obtain ⟨he,hU⟩ := (on_row ha').mp hx
    have hf : waits g q d := by
      by_contra hn
      obtain ⟨hx,hy⟩ := enclosed hU hs hw₀ hn
      have left := h0 he _ (mem_insert_self _ _)
        (inside_block ho (g.mem_parts _ _) hw₀ (g.block_self _ _) hx)
      have right := h0 he _ (mem_insert_of_mem (mem_singleton_self _))
        (inside_block ho (g.mem_parts _ _) hw₀ (g.block_self _ _) hy)
      exact he (g.block_eq.mp (left.trans right.symm))
    obtain ⟨B,hB,hb⟩ := lifts_to ho hU
    obtain ⟨x,hx⟩ := g.nonempty_part (parent_part ha')
    have heq := ((g.eq_of_in_part hw₀ x).mp (hs hx)).trans
      ((g.eq_of_in_part (parent_part (at_site hf hB).1) x).mp (hb hx)).symm
    exact (on_row hw').mpr ⟨hf,heq.symm ▸ hB⟩
  · intro hx
    obtain ⟨he,ht⟩ := (on_row hw').mp hx
    obtain ⟨B,hB,hb⟩ := has_prior ho ht
    rw [← h0 (prior_wait ho he) _ hB hb]
    exact (at_site (prior_wait ho he) hB).2

theorem inherited (ho : r.old ⊆ q.old) (hw : W ∈ traffic g P F q J)
    (h1 : (before g P F r J W).card ≤ 1) : key g P F J W ∈ labels g P F J r := by
  obtain ⟨U,hu⟩ := prior ho hw
  refine mem_image.mpr ⟨_,(mem_filter.mp hu).1,?_⟩
  funext d
  by_cases hd : g.target P F d = J
  · simp [key,Net.isolate,hd]
    have he := keep ho hw hu h1 hd
    rcases bit_cases (word g U d) with h|h
    · exact h.trans (not_not.mp (mt he.mpr (not_not.mpr h))).symm
    exact h.trans ((bit_cases _).resolve_left (he.mp (ne_zero_of_eq_one h))).symm
  simp [key,Net.isolate,hd]

end Sizes
end
end R65.Ledger
