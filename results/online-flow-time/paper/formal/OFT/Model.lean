module

public import OFT.Base

/-!
All comparisons use cumulative service. A trajectory is feasible when
it has no service before release, unit aggregate capacity, and an actual
first hitting time for every completion. The capacity inequality implies
1-Lipschitz continuity. A comparator is arbitrary, with no clairvoyance
restriction. Every cost is the named sum of completion minus release.
-/

@[expose] public section

noncomputable section
namespace OFT
open Finset

structure Run (ι : Type) where
  y : ι → ℝ → ℝ
  C : ι → ℝ

variable {ι : Type} [Fintype ι]
variable {r p : ι → ℝ} {A : Run ι}

/-- Capacity is imposed also on negative times, with all releases nonnegative. -/
structure Feasible (r p : ι → ℝ) (A : Run ι) : Prop where
  release : ∀ i, 0 ≤ r i
  size : ∀ i, 0 < p i
  start : ∀ i t, t ≤ r i → A.y i t = 0
  mono : ∀ i, Monotone (A.y i)
  upper : ∀ i t, A.y i t ≤ p i
  capacity : ∀ a b : ℝ, a ≤ b → ∑ i, (A.y i b - A.y i a) ≤ b - a
  hits : ∀ i t, A.y i t = p i ↔ A.C i ≤ t

def Run.flow (A : Run ι) (r : ι → ℝ) : ℝ := ∑ i, (A.C i - r i)

def Run.jobs (A : Run ι) (r : ι → ℝ) (t : ℝ) : Finset ι :=
  univ.filter fun i => r i ≤ t ∧ t < A.C i

def Run.queue (A : Run ι) (r : ι → ℝ) (t : ℝ) : ℝ := ((A.jobs r t).card : ℝ)

@[simp] theorem Run.mem_jobs {t : ℝ} {i : ι} :
    i ∈ A.jobs r t ↔ r i ≤ t ∧ t < A.C i := by simp [jobs]

theorem Run.queue_count (A : Run ι) (r : ι → ℝ) (t : ℝ) :
    A.queue r t = ∑ i, if r i ≤ t ∧ t < A.C i then (1 : ℝ) else 0 := by
  simp [Run.queue,Run.jobs]

theorem Run.queue_nonneg (A : Run ι) (r : ι → ℝ) (t : ℝ) : 0 ≤ A.queue r t := by
  unfold Run.queue; positivity

theorem Feasible.init (h : Feasible r p A) (i : ι) : A.y i 0 = 0 :=
  h.start i 0 (h.release i)

theorem Feasible.nn (h : Feasible r p A) (i : ι) (t : ℝ) : 0 ≤ A.y i t := by
  rcases le_total t 0 with ht | ht
  · exact (h.start i t (ht.trans (h.release i))).symm.le
  · exact (h.init i).symm.le.trans (h.mono i ht)

theorem Feasible.finish_gt (h : Feasible r p A) (i : ι) : r i < A.C i := by
  by_contra! e
  exact (h.size i).ne (by rw [← h.start i (r i) le_rfl, (h.hits i (r i)).mpr e])

theorem Feasible.cost_nn (h : Feasible r p A) : 0 ≤ A.flow r :=
  sum_nonneg fun i _ => sub_nonneg.mpr (h.finish_gt i).le

theorem Feasible.cap (h : Feasible r p A) {a b : ℝ} (hab : a ≤ b) (S : Finset ι) :
    ∑ i ∈ S, (A.y i b - A.y i a) ≤ b - a :=
  le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => sub_nonneg.mpr (h.mono i hab))) (h.capacity a b hab)

theorem Feasible.speed (h : Feasible r p A) (i : ι) {a b : ℝ} (hab : a ≤ b) :
    A.y i b - A.y i a ≤ b - a := by
  simpa using h.cap hab {i}

theorem Feasible.cost_lb (h : Feasible r p A) (i : ι) : p i ≤ A.C i - r i := by
  have e := h.speed i (h.finish_gt i).le
  rwa [h.start i _ le_rfl, (h.hits i _).mpr le_rfl,sub_zero] at e

theorem Feasible.cap_zero (h : Feasible r p A) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i, A.y i t ≤ t := by simpa [h.init] using h.capacity 0 t ht

/-- Identical external completion events strictly before t. The schedule's
own choices are intentionally absent. -/
def SameFeedback (A B : Run ι) (t : ℝ) : Prop :=
  ∀ i, A.C i < t ∨ B.C i < t → A.C i = B.C i

/-- Two runs whose a priori information and release/list history coincide
through the horizon T. Public promises such as the size cap are fixed in
the comparison. -/
def BlindUntil (A B : Run ι) (T : ℝ) : Prop :=
  ∀ t, t ≤ T → SameFeedback A B t → ∀ i, A.y i t = B.y i t

omit [Fintype ι] in
theorem BlindUntil.symm {B : Run ι} {T : ℝ} (h : BlindUntil A B T) :
    BlindUntil B A T :=
  fun t ht e i => (h t ht (fun k hk => (e k hk.symm).symm) i).symm

/-- No use of action histories in this causality lemma. If all lengths
that differ are strictly above the service in the reference run at t,
then the second run has the same service by t. -/
theorem unchanged {B : Run ι} {r' p' : ι → ℝ} {t : ℝ}
    (ha : Feasible r p A) (hb : Feasible r' p' B)
    (blind : BlindUntil A B t)
    (spare : ∀ i, p i ≠ p' i → A.y i t < p i ∧ A.y i t < p' i) :
    ∀ i, A.y i t = B.y i t := by
  classical
  apply blind t le_rfl
  by_contra hn
  unfold SameFeedback at hn
  push Not at hn
  obtain ⟨i,hlt,hne⟩ := hn
  let S := univ.filter fun k => A.C k ≠ B.C k
  have hi : i ∈ S := by simp [S,hne]
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image (fun j => min (A.C j) (B.C j)) ⟨i,hi⟩
  have jne := (mem_filter.mp hj).2
  let z := min (A.C j) (B.C j)
  have zt : z ≤ t := (hmin i hi).trans (lt_of_lt_of_le (min_lt_iff.mpr hlt) le_rfl).le
  have hf : SameFeedback A B z := by
    intro k hk
    by_contra hk'
    exact not_lt.mpr (hmin k (mem_filter.mpr ⟨mem_univ _,hk'⟩)) (min_lt_iff.mpr hk)
  have e := blind z zt hf j
  rcases lt_or_gt_of_ne jne with he|he
  · have ez : z = A.C j := min_eq_left he.le
    rw [ez,(ha.hits j _).mpr le_rfl] at e
    have hne' : p j ≠ p' j := by
      intro h
      exact he.not_ge ((hb.hits j _).mp (e.symm.trans h))
    exact (spare j hne').1.not_ge (((ha.hits j _).mpr (show A.C j ≤ t by rwa [ez] at zt)).ge)
  · have ez : z = B.C j := min_eq_right he.le
    rw [ez,(hb.hits j _).mpr le_rfl] at e
    have hne' : p j ≠ p' j := by
      intro h
      exact he.not_ge ((ha.hits j _).mp (e.trans h.symm))
    exact (spare j hne').2.not_ge (e.ge.trans (ha.mono j (by rwa [ez] at zt)))

/-- Coupling when the reference value of job i is the largest permitted one. -/
theorem coupled {B : Run ι} {p' : ι → ℝ} (ha : Feasible r p A)
    (hb : Feasible r p' B) (i : ι) (hle : p' i ≤ p i)
    (other : ∀ j, j ≠ i → p j = p' j)
    (blind : ∀ t, BlindUntil A B t) (t : ℝ) :
    p' i - B.y i t = max (p' i - A.y i t) 0 ∧
    (t < B.C i ↔ A.y i t < p' i) := by
  have nd : ∀ j, p j ≠ p' j → j = i := fun j h => by_contra fun hj => h (other j hj)
  by_cases h : A.y i t < p' i
  · have e := unchanged ha hb (blind t) fun j hj => by
      rw [nd j hj]; exact ⟨h.trans_le hle,h⟩
    rw [← e i, max_eq_left (by linarith : 0 ≤ p' i - A.y i t)]
    have hne : ¬B.C i ≤ t := fun ht => h.ne ((e i).trans ((hb.hits i t).mpr ht))
    exact ⟨rfl,iff_of_true (lt_of_not_ge hne) h⟩
  · have hf : B.C i ≤ t := by
      by_contra hn
      have hlt : B.y i t < p' i := lt_of_le_of_ne (hb.upper i t) (fun e => hn ((hb.hits i t).mp e))
      have e := unchanged hb ha (blind t).symm fun j hj => by
        rw [nd j (Ne.symm hj)]; exact ⟨hlt,hlt.trans_le hle⟩
      exact h (by rwa [← e i])
    rw [(hb.hits i t).mpr hf,sub_self,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    exact ⟨rfl,iff_of_false (not_lt.mpr hf) h⟩

end OFT
