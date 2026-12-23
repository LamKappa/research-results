module

public import OFT.Stream

/-! Integer endpoint service and the actual slotted machine model. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

variable {ι : Type} [Fintype ι] {A : Run ι} {r p : ι → ℝ}

/-- Entire slots are idle or devoted to a single job. -/
def Run.Slots (A : Run ι) := ∀ k : ℕ,
  (∀ i t, (k:ℝ) ≤ t → t ≤ (k:ℝ)+1 → A.y i t = A.y i k) ∨
  (∃ i, (∀ t, (k:ℝ) ≤ t → t ≤ (k:ℝ)+1 → A.y i t = A.y i k + (t-k)) ∧
    ∀ j, j ≠ i → ∀ t, (k:ℝ) ≤ t → t ≤ (k:ℝ)+1 → A.y j t = A.y j k)

theorem Feasible.slots (ha : Feasible r p A) (hg : A.OnGrid) : A.Slots := by
  classical
  intro k
  have hk : (k:ℝ) ≤ (k:ℝ)+1 := by linarith
  by_cases h : ∀ i, A.y i ((k:ℝ)+1) = A.y i k
  · exact Or.inl (fun i t ht ht' =>
      le_antisymm ((ha.mono i ht').trans (h i).le) (ha.mono i ht))
  push Not at h
  obtain ⟨i,hi⟩ := h
  have ht : A.y i ((k:ℝ)+1) - A.y i k = 1 := by
    obtain ⟨n,hn⟩ := (hg i _ ((NatTime.nat k).add NatTime.one)).sub
      (hg i _ (NatTime.nat k)) (ha.mono i hk)
    have hn' : 0 < n := by
      have h' := lt_of_le_of_ne (ha.mono i hk) (Ne.symm hi)
      exact_mod_cast (show 0 < (n:ℝ) by linarith)
    have he : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn')
    linarith [ha.speed i hk]
  right
  refine ⟨i,?_,?_⟩
  · intro t ht' ht''
    linarith [ha.speed i ht',ha.speed i ht'']
  · intro j hj t hl hu
    have h' := ha.cap hk {j,i}
    rw [sum_pair hj] at h'
    linarith [ha.mono j hl,ha.mono j hu]

theorem Feasible.onGrid (ha : Feasible r p A) (hs : A.Slots) : A.OnGrid := by
  rintro i _ ⟨k,rfl⟩
  induction k with
  | zero => simp [ha.init]
  | succ k ih =>
    rw [Nat.cast_succ]
    have hk : (k:ℝ) ≤ (k:ℝ)+1 := by linarith
    rcases hs k with h|⟨j,h,h'⟩
    · rwa [h i _ hk le_rfl]
    by_cases he : i = j
    · subst j
      rw [h _ hk le_rfl,add_sub_cancel_left]
      exact ih.add NatTime.one
    · rwa [h' i he _ hk le_rfl]

def Legal (slot : Bool) (r p : ι → ℝ) (A : Run ι) :=
  Feasible r p A ∧ (slot = true → A.Slots)

end OFT
