module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Elementary processed-length and disclosure data. Jobs are represented
by lists of *successive positive gaps*. Endpoints are cumulative sums. -/

@[expose] public section

namespace OFT

abbrev Gaps := List ℝ

def Positive (g : Gaps) := ∀ x ∈ g, 0 < x

def MaxGap : Gaps → ℝ
  | [] => 0
  | a :: g => max a (MaxGap g)

@[simp] theorem maxGap_nil : MaxGap [] = 0 := rfl
@[simp] theorem maxGap_cons (a : ℝ) (g : Gaps) : MaxGap (a :: g) = max a (MaxGap g) := rfl

theorem maxGap_nonneg (g : Gaps) : 0 ≤ MaxGap g := by
  induction g with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right _ _)

theorem le_maxGap {a : ℝ} {g : Gaps} (ha : a ∈ g) : a ≤ MaxGap g := by
  induction g with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem maxGap_le {g : Gaps} {z : ℝ} (hz : 0 ≤ z) (h : ∀ a ∈ g, a ≤ z) :
    MaxGap g ≤ z := by
  induction g with
  | nil => exact hz
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    exact max_le h.1 (ih h.2)

theorem Positive.cons_iff {a : ℝ} {g : Gaps} :
    Positive (a :: g) ↔ 0 < a ∧ Positive g := by
  simp [Positive]

theorem Positive.of_append {g f : Gaps} (h : Positive (g ++ f)) : Positive g :=
  fun _ hm => h _ (List.mem_append_left _ hm)

theorem Positive.sum_nonneg {g : Gaps} (h : Positive g) : 0 ≤ g.sum := by
  induction g with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.sum_cons]
    exact add_nonneg (Positive.cons_iff.mp h).1.le (ih (Positive.cons_iff.mp h).2)

theorem Positive.sum_pos {g : Gaps} (h : Positive g) (hne : g ≠ []) : 0 < g.sum := by
  cases g with
  | nil => contradiction
  | cons x xs =>
    rw [List.sum_cons]
    exact add_pos_of_pos_of_nonneg (Positive.cons_iff.mp h).1 (Positive.cons_iff.mp h).2.sum_nonneg

theorem sum_le_len_max (g : Gaps) : g.sum ≤ (g.length : ℝ) * MaxGap g := by
  induction g with
  | nil => simp
  | cons a g ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm]
    exact add_le_add (ih.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))) (le_max_left _ _)

/-- Controls the total work of *every* prefix, including the empty one. -/
def PrefixBound (g : Gaps) (Λ : ℝ) : Prop :=
  ∀ u v : Gaps, g = u ++ v → u.sum ≤ Λ * MaxGap u

theorem PrefixBound.realized {g h : Gaps} {Λ : ℝ} (hf : PrefixBound (g ++ h) Λ) :
    PrefixBound g Λ := by
  intro u v e
  apply hf u (v ++ h)
  rw [e, List.append_assoc]

theorem PrefixBound.full {g : Gaps} {Λ : ℝ} (hf : PrefixBound g Λ) :
    g.sum ≤ Λ * MaxGap g := hf _ [] (by simp)

theorem PrefixBound.mono {g : Gaps} {Λ M : ℝ} (hf : PrefixBound g Λ) (h : Λ ≤ M) :
    PrefixBound g M := fun u v e => (hf u v e).trans (mul_le_mul_of_nonneg_right h (maxGap_nonneg u))

theorem PrefixBound.of_length {m : ℕ} {g : Gaps} (h : g.length ≤ m) :
    PrefixBound g m := by
  intro u v e
  subst g
  have hc : (u.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.le_trans (Nat.le_add_right _ v.length) (by simpa using h : u.length + v.length ≤ m))
  exact (sum_le_len_max u).trans (mul_le_mul_of_nonneg_right hc (maxGap_nonneg u))

theorem PrefixBound.of_span {a μ : ℝ} {g : Gaps}
    (hp : Positive (a::g)) (hs : (a::g).sum ≤ μ * a) (hμ : 0 ≤ μ) :
    PrefixBound (a::g) μ := by
  intro u v e
  cases u with
  | nil => simp
  | cons b t =>
    simp only [List.cons_append, List.cons.injEq] at e
    rcases e with ⟨rfl,rfl⟩
    have nv : 0 ≤ v.sum := Positive.sum_nonneg (fun x hx => hp _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
    have step : (a::t).sum ≤ (a::(t ++ v)).sum := by
      rw [List.sum_cons,List.sum_cons,List.sum_append]
      exact add_le_add le_rfl (le_add_of_nonneg_right nv)
    exact (step.trans hs).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hμ)

theorem PrefixBound.inter {a b : ℝ} {g : Gaps} (ha : PrefixBound g a) (hb : PrefixBound g b) :
    PrefixBound g (min a b) := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- The full possible-size list has a bounded number of entries and bounded span. -/
structure Table (m : ℕ) (μ : ℝ) where
  first : ℝ
  later : Gaps
  positive : Positive (first::later)
  count : (first::later).length ≤ m
  span : (first::later).sum ≤ μ * first

def Table.gaps {m : ℕ} {μ : ℝ} (t : Table m μ) := t.first::t.later

theorem Table.prefix {m : ℕ} {μ : ℝ} (t : Table m μ) (hμ : 1 ≤ μ) :
    PrefixBound t.gaps (min (m:ℝ) μ) :=
  (PrefixBound.of_length t.count).inter (PrefixBound.of_span t.positive t.span (by linarith))

end OFT
