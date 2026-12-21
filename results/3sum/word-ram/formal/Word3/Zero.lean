import Word3.ZeroCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring

/-!
A cell may have any finite number of records, indexed by ι. Equal scores and
cancelling signed weights are permitted. Only the number of *different scores*
is capped. The support is used to prove existence, never passed to the code.
-/

namespace Word3.Zero

variable {ι : Type*}

def moment (r : Finset ι) (s : ι → ℕ) (w : ι → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ r, w i * (s i : ℤ)^j

def atZero (r : Finset ι) (s : ι → ℕ) (w : ι → ℤ) : ℤ :=
  ∑ i ∈ r, if s i = 0 then w i else 0

def poly : List ℕ → ℕ → ℤ
  | [], _ => 1
  | t :: ts, x => ((t : ℤ) - x) * poly ts x

theorem poly_zero (ts : List ℕ) : poly ts 0 = denom ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [poly, denom, ih]

theorem poly_eq_zero (ts : List ℕ) (x : ℕ) : poly ts x = 0 ↔ x ∈ ts := by
  induction ts with
  | nil => simp [poly]
  | cons t ts ih => simp [poly, sub_eq_zero, ih, eq_comm]

theorem poly_append (ts us : List ℕ) (x : ℕ) :
    poly (ts ++ us) x = poly ts x * poly us x := by
  induction ts with
  | nil => simp [poly]
  | cons t ts ih => simp [poly, ih, mul_assoc]

theorem applyRoots_moment (r : Finset ι) (s : ι → ℕ) (w : ι → ℤ)
    (ts : List ℕ) (j : ℕ) :
    applyRoots (moment r s w) ts j =
      ∑ i ∈ r, poly ts (s i) * (w i * (s i : ℤ)^j) := by
  induction ts generalizing j with
  | nil => simp [applyRoots, moment, poly]
  | cons t ts ih =>
    rw [applyRoots, ih, ih, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [poly, pow_succ]
    ring

/-- Positive unit masses make the polynomial-square test exact. -/
theorem passes_iff (r : Finset ι) (s : ι → ℕ) (ts : List ℕ) :
    passes (moment r s (fun _ => 1)) ts = true ↔ ∀ i ∈ r, s i ∈ ts := by
  have ht : applyRoots (moment r s (fun _ => 1)) (ts ++ ts) 0 =
      ∑ i ∈ r, poly ts (s i)^2 := by
    simp [applyRoots_moment, poly_append, sq]
  rw [passes, ht, beq_iff_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [sq_eq_zero_iff, poly_eq_zero]

theorem select_some {B K : ℕ} {r : Finset ι} {s : ι → ℕ} {u : ℕ → ℤ}
    (hb : ∀ i ∈ r, s i ≤ B) (hk : (r.image s).card ≤ K)
    (hu : ∀ j ≤ 2*K, u j = moment r s (fun _ => 1) j) :
    ∃ ts, select B K u = some ts ∧ ts.length = K ∧ ∀ i ∈ r, s i ∈ ts := by
  rw [select_congr hu]
  let xs := (r.image s).toList
  let ys := xs ++ List.replicate (K - xs.length) 0
  have hlen : xs.length ≤ K := by simpa [xs] using hk
  have hys : ys ∈ tuples B K := by
    apply mem_tuples.mpr
    constructor
    · simp [ys, Nat.add_sub_of_le hlen]
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ht)
        exact hb _ hi
      · exact (List.mem_replicate.mp ht).2 ▸ Nat.zero_le _
  have hp : passes (moment r s (fun _ => 1)) ys = true :=
    (passes_iff r s ys).mpr fun i hi =>
      List.mem_append.mpr (.inl (Finset.mem_toList.mpr (Finset.mem_image_of_mem s hi)))
  have hex : (select B K (moment r s (fun _ => 1))).isSome = true :=
    List.find?_isSome.mpr ⟨ys, hys, hp⟩
  obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp hex
  exact ⟨ts, hts, (mem_tuples.mp (List.mem_of_find?_eq_some hts)).1,
    (passes_iff r s ts).mp (List.find?_some hts)⟩

theorem denom_ne_zero (ts : List ℕ) : denom (positiveRoots ts) ≠ 0 := by
  rw [← poly_zero, Ne, poly_eq_zero]
  simp [positiveRoots]

theorem exact_numerator {r : Finset ι} {s : ι → ℕ} (w : ι → ℤ) {ts : List ℕ}
    (hc : ∀ i ∈ r, s i ∈ ts) :
    applyRoots (moment r s w) (positiveRoots ts) 0 =
      denom (positiveRoots ts) * atZero r s w := by
  rw [applyRoots_moment, atZero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : s i = 0
  · simp [h, poly_zero]
  · have hm : s i ∈ positiveRoots ts := List.mem_filter.mpr ⟨hc i hi, by simp [h]⟩
    simp [h, (poly_eq_zero _ _).mpr hm]

theorem readChannel_correct {K : ℕ} {r : Finset ι} {s : ι → ℕ} {w : ι → ℤ}
    {ts : List ℕ} {v : ℕ → ℤ}
    (ht : ts.length = K) (hc : ∀ i ∈ r, s i ∈ ts)
    (hv : ∀ j ≤ K, v j = moment r s w j) :
    readChannel ts v = atZero r s w := by
  rw [readChannel_congr ts ht hv]
  simp only [readChannel, exact_numerator w hc]
  exact Int.mul_ediv_cancel_left _ (denom_ne_zero ts)

theorem recover_correct {B K : ℕ} {r : Finset ι} {s : ι → ℕ} {w : ι → ℤ}
    {u v : ℕ → ℤ}
    (hb : ∀ i ∈ r, s i ≤ B) (hk : (r.image s).card ≤ K)
    (hu : ∀ j ≤ 2*K, u j = moment r s (fun _ => 1) j)
    (hv : ∀ j ≤ K, v j = moment r s w j) :
    recover B K u v = ∑ i ∈ r, if s i = 0 then w i else 0 := by
  obtain ⟨ts, ht, hl, hc⟩ := select_some hb hk hu
  rw [recover, ht]
  exact readChannel_correct hl hc hv

/-- One support search and two exact divisions, including the empty case. -/
theorem recoverPair_correct {B K : ℕ} {r : Finset ι} {s : ι → ℕ} {a b : ι → ℤ}
    {u v w : ℕ → ℤ}
    (hb : ∀ i ∈ r, s i ≤ B) (hk : (r.image s).card ≤ K)
    (hu : ∀ j ≤ 2*K, u j = moment r s (fun _ => 1) j)
    (hv : ∀ j ≤ K, v j = moment r s a j)
    (hw : ∀ j ≤ K, w j = moment r s b j) :
    recoverPair B K u v w = (atZero r s a, atZero r s b) := by
  obtain ⟨ts, ht, hl, hc⟩ := select_some hb hk hu
  rw [recoverPair, ht]
  exact Prod.ext (readChannel_correct hl hc hv) (readChannel_correct hl hc hw)

/-- Existence is read from the positive multiplicity channel, never the signed one. -/
theorem atZero_pos_iff {r : Finset ι} {s : ι → ℕ} {a : ι → ℤ}
    (ha : ∀ i ∈ r, 0 < a i) :
    0 < atZero r s a ↔ ∃ i ∈ r, s i = 0 := by
  constructor
  · intro h
    by_contra hn
    have hz : atZero r s a = 0 := Finset.sum_eq_zero fun i hi =>
      ite_eq_right (fun hs => hn ⟨i, hi, hs⟩)
    exact (ne_of_gt h) hz
  · rintro ⟨i, hi, h⟩
    apply Finset.sum_pos'
    · intro j hj
      split
      · exact (ha j hj).le
      · exact le_rfl
    · exact ⟨i, hi, by simpa [h] using ha i hi⟩

theorem recoverPair_pos_iff {B K : ℕ} {r : Finset ι} {s : ι → ℕ} {a b : ι → ℤ}
    {u v w : ℕ → ℤ}
    (hb : ∀ i ∈ r, s i ≤ B) (hk : (r.image s).card ≤ K)
    (hu : ∀ j ≤ 2*K, u j = moment r s (fun _ => 1) j)
    (hv : ∀ j ≤ K, v j = moment r s a j)
    (hw : ∀ j ≤ K, w j = moment r s b j)
    (ha : ∀ i ∈ r, 0 < a i) :
    0 < (recoverPair B K u v w).1 ↔ ∃ i ∈ r, s i = 0 := by
  rw [recoverPair_correct hb hk hu hv hw]
  exact atZero_pos_iff ha

end Word3.Zero
