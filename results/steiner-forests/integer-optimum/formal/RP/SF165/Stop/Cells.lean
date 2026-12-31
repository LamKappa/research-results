import RP.SF167.StablePrices
import RP.SF167.Rent

/-! A cut set is a family of oriented splits of the same physical
tree. Fees and prize sums are kept in their original rational scale. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {a b t u : ℚ}

def eligible (s : I → Finset V) (R : Finset I) (A : Finset V) :=
  A.powerset.filter (Apart s R)

omit [DecidableEq V] [DecidableEq I] in
theorem eligible_empty (s : I → Finset V) (R : Finset I) (A : Finset V) :
    ∅ ∈ eligible s R A := by simp [eligible,Apart]

def price (s : I → Finset V) (R : Finset I) (A : Finset V) (p : V → ℚ) :=
  ((eligible s R A).image fun B => ∑ v ∈ B, p v).max'
    ((show (eligible s R A).Nonempty from ⟨∅,eligible_empty ..⟩).image _)

omit [DecidableEq V] [DecidableEq I] in
theorem pick (s : I → Finset V) (R : Finset I) (A : Finset V) (p : V → ℚ) :
    ∃ B ⊆ A, Apart s R B ∧ (∑ v ∈ B, p v) = price s R A p := by
  have h : price s R A p ∈ ((eligible s R A).image fun B => ∑ v ∈ B, p v) := max'_mem ..
  obtain ⟨B,hb,he⟩ := mem_image.mp h
  exact ⟨B,mem_powerset.mp (mem_filter.mp hb).1,(mem_filter.mp hb).2,he⟩

omit [DecidableEq V] [DecidableEq I] in
theorem lower (hb : B ⊆ A) (ha : Apart s R B) (p : V → ℚ) :
    ∑ v ∈ B, p v ≤ price s R A p := by
  apply le_max'
  exact mem_image.mpr ⟨B,mem_filter.mpr ⟨mem_powerset.mpr hb,ha⟩,rfl⟩

omit [DecidableEq V] [DecidableEq I] in
theorem upper (h : ∀ B ⊆ A, Apart s R B → ∑ v ∈ B, p v ≤ t) :
    price s R A p ≤ t := by
  obtain ⟨B,hb,ha,he⟩ := pick s R A p
  exact he.symm.trans_le (h _ hb ha)

omit [DecidableEq V] [DecidableEq I] in
theorem nonneg (s : I → Finset V) (R : Finset I) (A : Finset V) (p : V → ℚ) :
    0 ≤ price s R A p := by
  simpa only [sum_empty] using lower (empty_subset A) (show Apart s R ∅ by simp [Apart]) p

omit [DecidableEq V] [DecidableEq I] in
theorem mono (s : I → Finset V) (h : R ⊆ T) (A : Finset V) (p : V → ℚ) :
    price s R A p ≤ price s T A p :=
  upper fun _ hb ha => lower hb (ha.more h) _

omit [DecidableEq V] [DecidableEq I] in
theorem peak_lower (s : I → Finset V) (R : Finset I) (A : Finset V) (p : V → ℚ) :
    peak p A ≤ price s R A p := by
  apply peak_le (nonneg ..)
  intro v hv
  have ha : Apart s R {v} := by simp [Apart]
  simpa only [sum_singleton] using lower (singleton_subset_iff.mpr hv) ha p

omit [DecidableEq V] [DecidableEq I] in
theorem empty (s : I → Finset V) (A : Finset V) (p : V → ℚ) :
    price s ∅ A p = peak p A :=
  le_antisymm (upper fun _ hb ha => peak_one p hb
    (card_le_one.mpr fun _ hx _ hy => ha _ hx _ hy (by simp [Same]))) (peak_lower ..)

omit [DecidableEq V] [DecidableEq I] in
theorem under (h : ∀ v ∈ A, p v ≤ q v) (s : I → Finset V) (R : Finset I) :
    price s R A p ≤ price s R A q :=
  upper fun _ hb ha => (sum_le_sum fun _ hv => h _ (hb hv)).trans (lower hb ha _)

def cell (s : I → Finset V) (R : Finset I) (A : Finset V) (x : V) :=
  A.filter fun y => Same s R y x

omit [DecidableEq I] [DecidableEq V] in
theorem cell_at (s : I → Finset V) (R : Finset I) (hx : x ∈ A) :
    x ∈ cell s R A x := mem_filter.mpr ⟨hx,Same.refl _ _ _⟩

omit [DecidableEq I] [DecidableEq V] in
theorem finer (h : R ⊆ T) (s : I → Finset V) (A : Finset V) (x : V) :
    cell s T A x ⊆ cell s R A x :=
  fun _ hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.sub h⟩

end
end R65.Stop.Cut
