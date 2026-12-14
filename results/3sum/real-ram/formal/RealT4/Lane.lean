import RealT4.DecodeMachine

noncomputable section
namespace RealT4

/-- A sum over a list, retaining every copy. -/
def total {α β : Type} [AddMonoid β] (xs : List α) (f : α → β) := (xs.map f).sum

@[simp] theorem total_nil {α β : Type} [AddMonoid β] (f : α → β) :
    total [] f = 0 := rfl
@[simp] theorem total_cons {α β : Type} [AddMonoid β] (x : α) (xs : List α) (f : α → β) :
    total (x::xs) f = f x + total xs f := by simp [total]
theorem total_congr {α β : Type} [AddMonoid β] (xs : List α) {f g : α → β}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g :=
  congrArg (fun z => z.sum) (List.map_congr_left h)
theorem total_zero {α β : Type} [AddMonoid β] {xs : List α} {f : α → β}
    (h : ∀ x ∈ xs, f x = 0) : total xs f = 0 := by
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact h x hx

theorem total_unique {α β : Type} [AddMonoid β] {xs : List α} (hxs : xs.Nodup)
    {t : α} (ht : t ∈ xs) (f : α → β) (h : ∀ x ∈ xs, x ≠ t → f x = 0) :
    total xs f = f t := by
  induction xs with
  | nil => simp at ht
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hxs
    rw [total_cons]
    rcases List.mem_cons.mp ht with rfl|he
    · rw [total_zero (xs:=xs) (f:=f) (fun y hy => h y (by simp [hy])
         (fun he => hx (he ▸ hy))), add_zero]
    · rw [h x (by simp) (by rintro rfl; contradiction), zero_add]
      exact ih hn he (fun y hy => h y (by simp [hy]))

theorem total_mul {α : Type} (xs : List α) (f : α → ℝ) (b : ℝ) :
    total xs (fun x => b * f x) = b * total xs f := List.sum_map_mul_left _ _ _

theorem total_abs {α : Type} (xs : List α) (f : α → ℤ) (b : ℕ)
    (h : ∀ x ∈ xs, (f x).natAbs ≤ b) :
    (total xs f).natAbs ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons, List.length_cons, Nat.succ_mul]
    have h₀ := h x (by simp)
    have h₁ := ih (fun y hy => h y (by simp [hy]))
    exact (Int.natAbs_add_le _ _).trans (by omega)

namespace Lane

/-- Coefficients are a ghost specification. No access to this function occurs in decodeP. -/
def tape (L : ℕ) (f : ℕ → ℤ) := ((List.range L).map f).reverse
def atScale (k L : ℕ) (f : ℕ → ℤ) : ℝ := val k (tape L f)
theorem step (k L : ℕ) (f : ℕ → ℤ) :
    atScale k (L+1) f = (f L : ℝ)*2^(k*L) + atScale k L f := by
  simp [atScale, tape, List.range_succ, val]
theorem map_add (k L : ℕ) (f g : ℕ → ℤ) :
    atScale k L (fun i => f i + g i) = atScale k L f + atScale k L g := by
  induction L with
  | zero => simp [atScale, tape, val]
  | succ L ih =>
    rw [step, step k L f, step k L g, ih, Int.cast_add]; ring

theorem flat_zero (k L : ℕ) : atScale k L (fun _ => 0) = 0 := by
  induction L with
  | zero => rfl
  | succ L ih => rw [step,ih]; simp

theorem map_total {α : Type} (k L : ℕ) (xs : List α) (f : α → ℕ → ℤ) :
    atScale k L (fun i => total xs (fun x => f x i)) =
    total xs (fun x => atScale k L (f x)) := by
  induction xs with
  | nil => exact flat_zero _ _
  | cons x xs ih => simp only [total_cons]; rw [map_add, ih]

def atom (a : ℕ) (z : ℤ) (i : ℕ) : ℤ := if a = i then z else 0

theorem atomic (k L a : ℕ) (z : ℤ) :
    atScale k L (atom a z) = if a < L then (z : ℝ)*2^(k*a) else 0 := by
  induction L with
  | zero => simp [atScale, tape, val]
  | succ L ih =>
    rw [step, ih]
    rcases lt_trichotomy a L with h|h|h
    · simp [atom,h,h.ne, Nat.lt_succ_of_lt h]
    · subst a; simp [atom]
    · simp [atom,h.ne',not_lt.mpr h.le,show ¬ a < L+1 by omega]

theorem unpack {M b L : ℕ} {δ : ℝ} (hδ : 0 < δ) (f : ℕ → ℤ)
    (bound : ∀ i < L, (f i).natAbs < 2^b)
    (hl : L ≤ M) (hb : b+1 ≤ M) (hc : 2^(b+1) ≤ M) :
    Machine.Runs M Machine.decodeP ((b,L,δ), δ * atScale (b+1) L f)
      ((List.range L).map f) (200*(L+1)*(b+2)) := by
  have bd : ∀ z ∈ tape L f, z.natAbs < 2^b := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    exact bound i (List.mem_range.mp hi)
  have len : (tape L f).length = L := by simp [tape]
  have h := Machine.decodeP_runs hδ _ bd (len.symm ▸ hl) hb hc
  rw [len, show (tape L f).reverse = (List.range L).map f from List.reverse_reverse _] at h
  exact h

end Lane
end RealT4
