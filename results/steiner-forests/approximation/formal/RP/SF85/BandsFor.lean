import RP.SF85.BandParameters
namespace R85.Parcel.Bucket
noncomputable section
open Finset Net
open scoped Classical
variable {V : Type} [DecidableEq V] {S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : V} {p : V → ℚ}
    {j : V → ℕ} {D₀ k m n : ℕ}

variable {C : Dial} {b₀ : V → ℚ} {levels : Finset ℚ}

def higherTags (b₀ p : V → ℚ) (H : Finset V) (i : V) :=
  if i ∈ H then peak p H else b₀ i

structure Shape (C : Dial) (p : V → ℚ) (L : Finset V) (b₀ : V → ℚ)
    (levels : Finset ℚ) : Prop where
  scale : SideScale L p b₀ levels (frac C)
  full : peak id levels=peak p L
  space : ∀ t ∈ levels,10*before levels t ≤ t
  upper : ∀ i ∈ L,b₀ i ≤ ratio C*p i

omit [DecidableEq V] in
theorem initial (C : Dial) (p : V → ℚ) : Shape C p ∅ (fun _ => 0) ∅ :=
  ⟨⟨frac_bounds C,by simp,by simp,by simp,by simp,by simp,by simp⟩,
    by simp [peak],by simp,by simp⟩

namespace Shape
variable (g₀ : Shape C p L b₀ levels) (h : Stride C p L H) (hne : H.Nonempty)
include g₀

omit [DecidableEq V] in
theorem top_le (ht : t ∈ levels) : t ≤ peak p L := by
  rw [← g₀.full]
  exact le_peak id ht

include h hne

omit [DecidableEq V] in
theorem top_lt (ht : t ∈ levels) : t < peak p H :=
  (g₀.top_le ht).trans_lt (h.strict_price hne)

omit [DecidableEq V] in
theorem before_old (ht : t ∈ levels) :
    before (insert (peak p H) levels) t = before levels t := by
  simp only [before,levelsBelow,filter_insert,ite_eq_right (g₀.top_lt h hne ht).asymm]

omit [DecidableEq V] in
theorem before_new :
    before (insert (peak p H) levels) (peak p H) = peak p L := by
  simp only [before,levelsBelow,filter_insert,lt_self_iff_false,ite_false,
    filter_true_of_mem (fun _ he => g₀.top_lt h hne he),g₀.full]

theorem binned (ht : t ∈ levels) :
    binAt (higherTags b₀ p H) (L ∪ H) t= binAt b₀ L t := by
  ext i
  rw [bin_iff,mem_union,bin_iff,higherTags]
  by_cases hi : i ∈ H
  · simp [hi,(g₀.top_lt h hne ht).ne',disjoint_right.mp h.dist.1 hi]
  simp [hi]

theorem added :
    binAt (higherTags b₀ p H) (L ∪ H) (peak p H) = H := by
  ext i
  rw [bin_iff,mem_union,higherTags]
  by_cases hi : i ∈ H
  · simp [hi]
  rw [ite_eq_right hi]
  constructor
  · rintro ⟨hl,he⟩
    exact ((g₀.top_lt h hne (g₀.scale.place _ (hl.resolve_right hi))).ne he).elim
  exact fun hh => (hi hh).elim

omit hne [DecidableEq V] in
theorem price (ht : t ∈ levels) (hx : x ∈ H) : t ≤ frac C*p x :=
  (g₀.top_le ht).trans (frac_times C (h.dist.price h.pos hx))

omit [DecidableEq V] in
theorem double (ht : t ∈ levels) : 2*t ≤ peak p H := by
  linarith only [g₀.top_le ht,h.gap_price hne,peak_nn p L]

theorem extend : Shape C p (L ∪ H) (higherTags b₀ p H) (insert (peak p H) levels) := by
  have hh := h.cap_pos hne
  let d := peak p H
  have tag (i) (hi : i ∈ L) : higherTags b₀ p H i=b₀ i :=
    ite_eq_right (disjoint_left.mp h.dist.1 hi)
  have tag' (i) (hi : i ∈ H) : higherTags b₀ p H i=d := ite_eq_left hi
  refine ⟨⟨g₀.scale.gap,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hh
    exact g₀.scale.active _ hu
  · intro u hu v hv hlt
    rcases mem_insert.mp hu with rfl|hu
    · rcases mem_insert.mp hv with rfl|hv
      · exact (lt_irrefl _ hlt).elim
      exact ((g₀.top_lt h hne hv).not_ge hlt.le).elim
    rcases mem_insert.mp hv with rfl|hv
    · exact g₀.double h hne hu
    exact g₀.scale.double _ hu _ hv hlt
  · intro i hi
    rcases mem_union.mp hi with h₁|h₁
    · rw [tag i h₁];exact mem_insert_of_mem (g₀.scale.place _ h₁)
    rw [tag' i h₁];exact mem_insert_self _ _
  · exact fun _ hi => (mem_union.mp hi).elim (g₀.scale.positive _) (h.pos _)
  · intro i hi
    rcases mem_union.mp hi with h₁|h₁
    · rw [tag i h₁]; exact g₀.scale.covers _ h₁
    rw [tag' i h₁]; exact le_peak _ h₁
  · intro i hi v hv hlt
    have hm : higherTags b₀ p H i ≤ d := by
      rcases mem_union.mp hi with h₁|h₁
      · rw [tag i h₁];exact (g₀.top_lt h hne (g₀.scale.place _ h₁)).le
      exact (tag' i h₁).le
    have hv' := (mem_insert.mp hv).resolve_left (hlt.trans_le hm).ne
    rcases mem_union.mp hi with h₁|h₁
    · rw [tag i h₁] at hlt
      exact g₀.scale.rate _ h₁ _ hv' hlt
    exact g₀.price h hv' h₁
  · rw [h.peak_eq hne]
    exact le_antisymm (peak_le hh.le (fun _ hu =>
      (mem_insert.mp hu).elim (fun h => h.le) (fun h' => (g₀.top_lt h hne h').le)))
      (le_peak id (mem_insert_self _ _))
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · rw [g₀.before_new h hne];exact h.gap_price hne
    rw [g₀.before_old h hne hu]
    exact g₀.space _ hu
  intro i hi
  rcases mem_union.mp hi with h₁|h₁
  · rw [tag i h₁];exact g₀.upper _ h₁
  rw [tag' i h₁]
  exact h.within _ h₁
end Shape

end
end R85.Parcel.Bucket

