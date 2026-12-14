import RealT4.Ordinal

noncomputable section
namespace RealT4.Board

abbrev Interval := Bounds Pt
abbrev Rectangle := Probe Pt

def lo (g : Grid) (r : Interval) := value g r.1 r.2.1
def hi (g : Grid) (r : Interval) := value g r.1 r.2.2

def good (g : Grid) (r : Interval) :=
  fine (blocks g) r.1 ∧ fine (side g) r.2.1 ∧ fine (side g) r.2.2

def between (g : Grid) (r : Interval) (p : Pt) :=
  decide (lo g r < value g r.1 p ∧ value g r.1 p < hi g r)

def window (g : Grid) (r : Interval) :=
  (square (side g)).filter (between g r)

def upto (d : ℕ) (l : List Pt) (j : ℕ) := l.countP (fun p => decide (ordinal d p < j))

def cumulative (g : Grid) (r : Interval) (j : ℕ) := upto (side g) (window g r) j
def area (g : Grid) := side g * side g

variable {g : Grid} {r : Interval} {p : Pt} {j : ℕ}

@[simp] theorem in_window : p ∈ window g r ↔
    fine (side g) p ∧ lo g r < value g r.1 p ∧ value g r.1 p < hi g r := by
  simp [window,between]

theorem window_size (g : Grid) (r : Interval) : (window g r).length ≤ area g :=
  (List.length_filter_le _ _).trans_eq (square_len _)

theorem cumulative_all (g : Grid) (r : Interval) :
    cumulative g r (area g) = (window g r).length := by
  apply List.countP_eq_length.mpr
  intro p hp
  exact decide_eq_true (toOrdinal (in_window.mp hp).1)

theorem upto_zero (l : List Pt) (d : ℕ) : upto d l 0 = 0 :=
  List.countP_eq_zero.mpr (by simp)

theorem upto_le (d : ℕ) (l : List Pt) (j : ℕ) : upto d l j ≤ l.length := List.countP_le_length

def scoreAt (d : ℕ) (L U x : ℝ) (j : ℕ) (p : Pt) : ℤ :=
  ((if x<U then 1 else 0) - (if x≤L then 1 else 0)) *
    (if ordinal d p<j then 1 else 0)

theorem score_count (d : ℕ) (L U : ℝ) (f : Pt → ℝ) (j : ℕ) (l : List Pt) :
    (total l (fun p => scoreAt d L U (f p) j p)).toNat =
      upto d (l.filter (fun p => decide (L < f p ∧ f p < U))) j := by
  by_cases hv : L<U
  · suffices (total l (fun p => scoreAt d L U (f p) j p)) =
        (upto d (l.filter (fun p => decide (L < f p ∧ f p < U))) j:ℤ) by
      rw [this,Int.toNat_natCast]
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [total_cons,ih]
      unfold upto scoreAt
      by_cases hl : L < f x
      · by_cases hu : f x<U
        · simp [hl,hu,not_le.mpr hl,List.countP_cons]
          split <;> omega
        · simp [hl,hu,not_le.mpr hl]
      · have he := le_of_not_gt hl
        have hu := he.trans_lt hv
        simp [hl,he,hu]
  · have h₀ : total l (fun p => scoreAt d L U (f p) j p) ≤ 0 := by
      induction l with
      | nil => exact le_rfl
      | cons x xs ih =>
        rw [total_cons]
        rw [scoreAt]
        by_cases he : f x < U
        · have hl := he.le.trans (le_of_not_gt hv)
          simpa [he,hl]
        · apply add_nonpos _ ih
          simp only [ite_eq_right he]
          split_ifs <;> decide
    have h1 : (l.filter (fun p => decide (L < f p ∧ f p < U)))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro a _
      simp only [decide_eq_true_eq]
      exact fun he => hv (he.1.trans he.2)
    rw [h1,Int.toNat_of_nonpos h₀];rfl

theorem window_score (g : Grid) (r : Interval) (j : ℕ) :
    (total (square (side g))
      (fun p => scoreAt (side g) (lo g r) (hi g r) (value g r.1 p) j p)).toNat =
      cumulative g r j :=
  score_count _ _ _ _ _ _

end RealT4.Board
