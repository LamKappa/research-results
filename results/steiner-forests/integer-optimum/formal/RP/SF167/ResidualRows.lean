import RP.SF167.MaskDrift
namespace R67.Era
open Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {i j : Mask D} {J K U W : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}

variable {X L : Finset E} {s : E → Mask D} {m : Mask D}

def unused (g : Net V E D) (P F : Finset E) (J : Finset V) (Z : Finset E)
    (b : Occ V E) := (weight g (tree g P F J \ Z) b:ℚ)

omit [Fintype D] in
theorem unused_nn (g : Net V E D) (P F : Finset E) (J : Finset V) (Z : Finset E)
    (b : Occ V E) : 0 ≤ unused g P F J Z b := Nat.cast_nonneg _

omit [Fintype D] in
theorem untouched (hs : crossings g L b ⊆ tree g P F J)
    (hx : ∀ e ∈ crossings g L b,e ∉ X) :
    (weight g L b:ℚ) ≤ unused g P F J X b :=
  Nat.cast_le.mpr (card_le_card (show crossings g L b ⊆ crossings g (tree g P F J \ X) b from
    fun _ he => mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs he,hx _ he⟩,(mem_filter.mp he).2⟩))

omit [Fintype D] in
theorem one_left (he : e ∈ crossings g (tree g P F J) b) (hx : e ∉ L) :
    1 ≤ unused g P F J L b := by
  refine Nat.one_le_cast.mpr (card_pos.mpr ⟨e,?_⟩)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1,hx⟩,(mem_filter.mp he).2⟩

theorem crossed (hc : ActualClock g P F h Y T) (hf : g.Minimal P F)
    (hb : b ∈ book g T) (hj : J ∈ owners g P F (letter g b)) :
    1 ≤ weight g (tree g P F J) b := by
  obtain ⟨d,hd,hd'⟩ := owner_iff.mp hj
  obtain ⟨e,he,he'⟩ := Net.touched_by hf (frozen hc (at_book.mp hb).1 (at_book.mp hb).2) hd
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr
    ⟨(mem_filter.mp he).1,he'.symm.trans hd'⟩,(mem_filter.mp he).2⟩⟩

omit [Fintype D] in
theorem own_width (hs : crossings g F b ⊆ tree g P F J) :
    weight g (tree g P F J) b = weight g F b := by
  apply le_antisymm (Net.width_mono tree_sub ..)
  exact card_le_card fun _ he => mem_filter.mpr ⟨hs he,(mem_filter.mp he).2⟩

theorem no_one (hc : ActualClock g P F h Y T) (hs : g.Routing P F s)
    (hb : b ∈ book g T) (hw : weight g F b = 1)
    (hz : pair (letter g b) m = 0) :
    ∀ e ∈ crossings g F b,e ∉ Net.support F s m := by
  intro e he hh
  obtain ⟨ha,hj⟩ := mem_filter.mp he
  have hl : letter g b=s e :=
    g.unique_row hs ha (frozen hc (at_book.mp hb).1 (at_book.mp hb).2) hj (by
      intro f hf hn
      by_contra hu
      exact hn (card_le_one.mp hw.le _ (mem_filter.mpr ⟨hf,hu⟩) _ he))
  exact (mem_filter.mp hh).2 (hl ▸ hz)

theorem one_of_two (hc : ActualClock g P F h Y T) (hs : g.Routing P F s)
    (hb : b ∈ book g T) (hw : weight g F b = 2)
    (hz : pair (letter g b) m ≠ 0) :
    ∃ e ∈ crossings g F b,e ∉ Net.support F s m := by
  obtain ⟨e,f,hne,he⟩ := card_eq_two.mp (show (crossings g F b).card=2 from hw)
  have h₁ : e ∈ crossings g F b := he.symm ▸ mem_insert_self ..
  have h₂ : f ∈ crossings g F b := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  by_contra! hn
  have heq : letter g b = s e+s f :=
    funext fun d => Docket.pair_eq hs (frozen hc (at_book.mp hb).1 (at_book.mp hb).2)
      hw h₁ h₂ hne d
  apply hz
  rw [heq,show pair (s e+s f) m=pair (s e) m+pair (s f) m by
        simp only [pair,Pi.add_apply,add_mul,sum_add_distrib],
       (bit_cases _).resolve_left (mem_filter.mp (hn _ h₁)).2,
       (bit_cases _).resolve_left (mem_filter.mp (hn _ h₂)).2]
  decide

theorem on_path (hc : ActualClock g P F h Y T) (hs : g.Routing P F s)
    (hb : b ∈ book g T) (hn : 0 < weight g F b)
    (ho : weight g F b ≤ 2 → crossings g F b ⊆ tree g P F J) (m : Mask D) :
    oddPay (weight g F b) (oddVal (letter g b) m) ≤ unused g P F J (Net.support F s m) b := by
  have ht := unused_nn g P F J (Net.support F s m) b
  rw [oddPay]
  split
  next hv =>
    rcases hv.eq_or_lt with he|he
    · rw [he,expectedAt,ite_eq_right (by decide : ¬(2:ℕ)=1),oddVal,oneBit]
      split
      · exact ht
      next hz =>
        obtain ⟨e,h₁,h₂⟩ := one_of_two hc hs hb he hz
        exact one_left (mem_filter.mpr ⟨ho hv h₁,(mem_filter.mp h₁).2⟩) h₂
    have hw : weight g F b=1 := by omega
    rw [hw,expectedAt,ite_eq_left rfl,oddVal,oneBit]
    split
    next hz =>
      have hh := untouched (ho hv) (no_one hc hs hb hw hz)
      rw [hw,Nat.cast_one] at hh
      simpa using hh
    simpa using ht
  exact ht
end
end R67.Era
