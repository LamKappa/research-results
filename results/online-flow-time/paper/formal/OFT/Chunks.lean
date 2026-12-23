module

public import OFT.Dyadic

/-! A nonempty prefix identifies one operation, by its final entry.
Operations of a fixed running class form one contiguous chunk, since
the grade cannot decrease. -/
@[expose] public section

noncomputable section
namespace OFT

def grade (u : Gaps) : ℤ := level (MaxGap u)

theorem maxGap_mono {u v : Gaps} (h : u <+: v) : MaxGap u ≤ MaxGap v :=
  maxGap_le (maxGap_nonneg v) (fun _ hx => le_maxGap (h.subset hx))

theorem maxGap_pos {u : Gaps} (p : Positive u) (h : u ≠ []) : 0 < MaxGap u := by
  cases u with
  | nil => contradiction
  | cons a u => exact (Positive.cons_iff.mp p).1.trans_le (le_max_left ..)

theorem grade_mono {u v : Gaps} (p : Positive u) (h : u ≠ []) (e : u <+: v) :
    grade u ≤ grade v := level_le (maxGap_pos p h) (maxGap_mono e)

theorem grade_floor {u : Gaps} (p : Positive u) (h : u ≠ []) :
    dy (grade u) ≤ MaxGap u := dy_level (maxGap_pos p h)

theorem grade_ceil (u : Gaps) : MaxGap u < dy (grade u + 1) := level_lt _

theorem Positive.prefix {u v : Gaps} (p : Positive v) (h : u <+: v) :
    Positive u := fun _ hx => p _ (h.subset hx)

theorem Positive.sum_le {u v : Gaps} (p : Positive v) (h : u <+: v) :
    u.sum ≤ v.sum := by
  obtain ⟨w,rfl⟩ := h
  rw [List.sum_append]
  exact le_add_of_nonneg_right (Positive.sum_nonneg fun x hx => p _ (List.mem_append_right _ hx))

def tally (g : Gaps) (k : ℤ) :=
  (g.inits.filter (fun u => decide (u ≠ [] ∧ grade u = k))).length

@[simp] theorem tally_nil (k : ℤ) : tally [] k = 0 := by simp [tally]
theorem tally_last (g : Gaps) (a : ℝ) (k : ℤ) :
    tally (g++[a]) k = tally g k + if grade (g++[a]) = k then 1 else 0 := by
  have h : [a].inits.tail = [[a]] := rfl
  simp only [tally,List.inits_append,h,List.map_cons,List.map_nil,List.filter_append,List.length_append]
  by_cases e : grade (g++[a]) = k <;> simp [e]

theorem tally_mono {u v : Gaps} (h : u <+: v) (k : ℤ) : tally u k ≤ tally v k := by
  obtain ⟨w,rfl⟩ := h
  simp [tally,List.inits_append]

def ChunkBound (g : Gaps) (m₂ : ℕ) := ∀ k, tally g k ≤ m₂

theorem ChunkBound.prefix {u v : Gaps} {m₂ : ℕ} (h : ChunkBound v m₂) (e : u <+: v) :
    ChunkBound u m₂ := fun k => (tally_mono e k).trans (h k)

def Allowance (g : Gaps) (Λ : ℝ) :=
  ∀ u : Gaps, u <+: g → u ≠ [] → u.sum ≤ Λ * dy (grade u + 1)

theorem PrefixBound.allow {g : Gaps} {Λ : ℝ} (h : PrefixBound g Λ) (hn : 0 ≤ Λ) :
    Allowance g Λ := by
  rintro u ⟨v,rfl⟩ _
  exact (h _ _ rfl).trans (mul_le_mul_of_nonneg_left (grade_ceil u).le hn)

theorem Allowance.inter {g : Gaps} {a b : ℝ} (ha : Allowance g a) (hb : Allowance g b) :
    Allowance g (min a b) := by
  rcases le_total a b with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]

/-- Charge the current chunk by its actual length in operations and
all lower chunks by one more copy of the maximum chunk count. -/
theorem chunk_work {u : Gaps} {m₂ : ℕ} (p : Positive u) (h : ChunkBound u m₂) :
    u.sum ≤ ((m₂:ℝ) + tally u (grade u)) * dy (grade u + 1) := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [List.sum_nil]
    exact mul_nonneg (by positivity) (dy_pos _).le
  | append_singleton u a ih =>
    have e := List.prefix_append u [a]
    have hu := h.prefix e
    have hp := p.prefix e
    have hd := (le_maxGap (g:=u++[a]) (by simp : a ∈ u++[a])).trans_lt (grade_ceil _)
    have hh := ih hp hu
    rw [List.sum_append,List.sum_singleton,tally_last,ite_eq_left rfl,Nat.cast_add,Nat.cast_one]
    by_cases hnil : u = []
    · subst u
      simp only [List.nil_append,List.sum_nil,tally_nil,Nat.cast_zero,zero_add] at hd ⊢
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m₂) (dy_pos (grade [a]+1)).le]
    rcases (grade_mono hp hnil e).eq_or_lt with he|he
    · rw [←he] at hd ⊢
      linarith
    · have he' : grade u + 1 ≤ grade (u++[a]) := by omega
      have hcnt : (tally u (grade u):ℝ) ≤ (m₂:ℝ) := by exact_mod_cast hu _
      have h1 := mul_le_mul (add_le_add le_rfl hcnt) (dy_mono he')
        (dy_pos _).le (show 0 ≤ (m₂:ℝ)+m₂ by positivity)
      rw [dy_succ (grade (u++[a]))] at hd ⊢
      have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (tally u (grade (u++[a]))))
        (dy_pos (grade (u++[a]))).le
      linarith only [hd,hh,h1,hn]

theorem ChunkBound.allow {g : Gaps} {m₂ : ℕ} (h : ChunkBound g m₂) (pg : Positive g) :
    Allowance g (2*m₂) := by
  intro u e _
  have hu := h.prefix e
  have hc : (tally u (grade u):ℝ) ≤ (m₂:ℝ) := by exact_mod_cast hu _
  exact (chunk_work (pg.prefix e) hu).trans
    (mul_le_mul_of_nonneg_right (by linarith) (dy_pos _).le)

end OFT
