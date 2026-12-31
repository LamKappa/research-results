import RP.SF165.Stop.Mesh
import RP.SF167.Rent

/-! A point may have several separated leaf intervals. Its last
right endpoint dominates their total length. A prefix winner gives
equality. -/

namespace R65.Stop.Mesh
noncomputable section
open R67.Net Finset
open scoped Classical
variable {g : Mesh} {P Q : ℕ → Prop} {n : ℕ} {t : ℚ}

def last (g : Mesh) (P : ℕ → Prop) :=
  peak (fun i => g.time (i+1)) (g.points.filter P)

theorem last_nn (g : Mesh) (P : ℕ → Prop) : 0 ≤ g.last P := peak_nn ..

theorem last_ge (hn : n ∈ g.points) (hp : P n) : g.time (n+1) ≤ g.last P :=
  le_peak _ (mem_filter.mpr ⟨hn,hp⟩)

theorem last_at (hp : 0 < g.last P) :
    ∃ n ∈ g.points, P n ∧ g.last P = g.time (n+1) := by
  have hh : (g.points.filter P).Nonempty := by
    by_contra! h
    have he := peak_le (p:=fun i => g.time (i+1)) (U:=g.points.filter P)
      (show (0:ℚ) ≤ 0 from le_rfl) (by simp [h])
    exact hp.not_ge he
  obtain ⟨i,hi,he⟩ := peak_owner (p:=fun j => g.time (j+1))
    (fun _ => g.nonnegative _) hh
  exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,he.symm⟩

theorem last_mono (h : ∀ n ∈ g.points, P n → Q n) : g.last P ≤ g.last Q :=
  peak_le (last_nn ..) fun _ hi =>
    last_ge (mem_filter.mp hi).1 (h _ (mem_filter.mp hi).1 (mem_filter.mp hi).2)

theorem last_le (ht : 0 ≤ t) (h : ∀ n ∈ g.points, P n → g.time (n+1) ≤ t) :
    g.last P ≤ t :=
  peak_le ht fun _ hi => h _ (mem_filter.mp hi).1 (mem_filter.mp hi).2

theorem last_exact (g : Mesh) (P : ℕ → Prop) : g.fits (g.last P) := by
  rcases (g.last_nn P).eq_or_lt with he|h
  · rw [← he]; exact ⟨R67.OnGrid.zero _,g.nonnegative _⟩
  obtain ⟨n,hn,_,he⟩ := last_at h
  rw [he]
  exact ⟨g.aligned _,g.rising.monotone (mem_range.mp hn)⟩

theorem duration_mono (h : ∀ n ∈ g.points, P n → Q n) :
    g.duration P ≤ g.duration Q := by
  apply area_mono
  intro i hi
  by_cases hp : P i
  · rw [mark_yes hp,mark_yes (h _ hi hp)]
  rw [mark_no hp]
  exact mark_nn _

theorem duration_le (g : Mesh) (P : ℕ → Prop) : g.duration P ≤ g.last P := by
  refine le_trans ?_ (duration_exact (g.last_exact P) (g.last_nn P)).le
  exact duration_mono fun i hi hp => (g.rising (Nat.lt_succ_self i)).trans_le (last_ge hi hp)

theorem last_paid (hp : ∀ n ∈ g.points, ∀ i ≤ n, P n → P i) (hi : g.time n < g.last P) :
    P n := by
  obtain ⟨j,hj,h,e⟩ := last_at ((g.nonnegative n).trans_lt hi)
  rw [e] at hi
  exact hp j hj n (Nat.le_of_lt_succ (g.rising.lt_iff_lt.mp hi)) h

theorem first_segment (hp : ∀ n ∈ g.points, ∀ i ≤ n, P n → P i) :
    g.duration P = g.last P :=
  le_antisymm (g.duration_le P) ((duration_exact (g.last_exact P) (g.last_nn P)).symm.trans_le
    (duration_mono fun _ _ => last_paid hp))

theorem area_count {X : Type} [DecidableEq X]
    (s : Finset X) (F : ℕ → Finset X) (h : ∀ i ∈ g.points, F i ⊆ s) :
    g.area (fun i => ((F i).card:ℚ)) = ∑ v ∈ s, g.duration (fun i => v ∈ F i) := by
  unfold duration
  rw [← area_sum]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [show (∑ v ∈ s, mark (v ∈ F i)) = ((F i).card:ℚ) by
    have he (v : X) : mark (v ∈ F i) = (if v ∈ F i then 1 else 0 : ℚ) := by
      by_cases hv : v ∈ F i <;> simp [hv,mark]
    rw [sum_congr rfl (fun v _ => he v),sum_ite_mem,inter_eq_right.mpr (h i hi),
      sum_const,nsmul_eq_mul,mul_one]]
end
end R65.Stop.Mesh
