import RealT4.Algebra

/-! First separating ancestor. No distinctness assumption on the original values. -/
namespace RealT4.Sep
def high (x t : ℕ) := x / 2^t
def region (x t : ℕ) := high x (t+1)
def lower (x t : ℕ) := high x t % 2 = 0
instance (x t : ℕ) : Decidable (lower x t) := inferInstanceAs (Decidable (high x t%2=0))
def splitAt (x t : ℕ) := (2*region x t+1)*2^t-1
def cut (x y t : ℕ) := region x t = region y t ∧ lower x t ∧ ¬lower y t
instance (x y t : ℕ) : Decidable (cut x y t) :=
  inferInstanceAs (Decidable (region x t=region y t ∧ lower x t ∧ ¬lower y t))

theorem shrink (x t : ℕ) : high x (t+1) = high x t / 2 := by
  simp [high,pow_succ,Nat.div_div_eq_div_mul]

theorem crossings (x y t : ℕ) :
    cut x y t ↔ high x t < high y t ∧ ¬high x (t+1) < high y (t+1) := by
  unfold cut lower region
  rw [shrink,shrink y t]
  omega

theorem coarsen {x y i j : ℕ} (h : high x i ≤ high y i) (e : i ≤ j) :
    high x j ≤ high y j := by
  induction j, e using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [shrink,shrink y];omega

theorem cut_unique {x y i j : ℕ} (a : cut x y i) (b : cut x y j) : i=j := by
  obtain ⟨ha,hb⟩ := (crossings _ _ _).mp a
  obtain ⟨hc,hd⟩ := (crossings _ _ _).mp b
  rcases lt_trichotomy i j with h|h|h
  · exact (not_le.mpr hc (coarsen (le_of_not_gt hb) h)).elim
  · exact h
  · exact (not_le.mpr ha (coarsen (le_of_not_gt hd) h)).elim

theorem cut_lt {x y t : ℕ} (h : cut x y t) : x < y := by
  by_contra e
  have hu : high y 0 ≤ high x 0 := by simpa [high] using (le_of_not_gt e)
  exact (not_le.mpr ((crossings _ _ _).mp h).1) (coarsen hu (Nat.zero_le t))

theorem cut_exists {x y n : ℕ} (he : x < y) (hy : y < 2^n) :
    ∃ i < n, cut x y i := by
  have h : high x n ≥ high y n := by simp [high,Nat.div_eq_of_lt hy]
  suffices ∀ j, high x j ≥ high y j → ∃ i < j, cut x y i from this _ h
  intro j
  induction j with
  | zero => simp [high,not_le.mpr he]
  | succ j ih =>
    intro hge
    rcases lt_or_ge (high x j) (high y j) with hlt|hge'
    · exact ⟨j,by omega,(crossings _ _ _).mpr ⟨hlt,not_lt.mpr hge⟩⟩
    · obtain ⟨i,hi,hc⟩ := ih hge'
      exact ⟨i,by omega,hc⟩

theorem pivot {x y t : ℕ} (h : cut x y t) :
    splitAt x t=splitAt y t ∧ x ≤ splitAt x t ∧ splitAt x t < y := by
  obtain ⟨he,ha,hb⟩ := h
  unfold splitAt
  rw [he]
  have hp : 0 < 2^t := by positivity
  have h₁ : high x t < 2*region y t+1 := by
    unfold region at *
    unfold lower at ha
    rw [shrink,shrink y] at he
    rw [shrink y];omega
  have h₂ : 2*region y t+1 ≤ high y t := by
    unfold region
    unfold lower at hb
    rw [shrink y];omega
  have h₃ := (Nat.div_lt_iff_lt_mul hp).mp h₁
  have h₄ := (Nat.le_div_iff_mul_le hp).mp h₂
  omega

theorem indicator {x y n : ℕ} (hy : y < 2^n) :
    (∑ i ∈ Finset.range n, if cut x y i then (1:ℤ) else 0) =
    if x<y then 1 else 0 := by
  by_cases he : x < y
  · obtain ⟨i,hi,h⟩ := cut_exists he hy
    rw [ite_eq_left he,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · simp [h]
    · intro j _ hn
      exact ite_eq_right (fun c => hn (cut_unique c h))
  · rw [ite_eq_right he]
    exact Finset.sum_eq_zero (fun _ _ => ite_eq_right (fun c => he (cut_lt c)))

end RealT4.Sep
