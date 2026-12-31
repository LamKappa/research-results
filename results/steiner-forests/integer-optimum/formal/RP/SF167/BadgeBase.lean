import RP.Ticket.Reports
import RP.SF167.Weights
namespace R67.Badge
open Finset R67
open Tickets (small Expansion col frac)
variable {V E D : Type} [Fintype D] [DecidableEq D] [QCode D]
  [Fintype V] [DecidableEq V] [DecidableEq E]
  {g : Net V E D} {P : Finset E} {h : History E}
  {i j : Mask D} {d n : ℕ}

def displayed (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ) :=
  (g.labels P h).filter fun i => frac n ≤ g.x P h i

def part (i j : Mask D) := ∀ d, i d ≠ 0 → j d ≠ 0
instance partDec (i j : Mask D) : Decidable (part i j) := by unfold part; infer_instance

def lower (g : Net V E D) (P : Finset E) (h : History E) (d : ℕ) (i : Mask D) :=
  (displayed g P h d).filter fun j => part j i

def cap (d : ℕ) := 2*d^2
def wanted (g : Net V E D) (P : Finset E) (h : History E) (d : ℕ) (i : Mask D) :=
  if g.x P h i ≤ 1 ∧ (lower g P h d i).card ≤ cap d then insert i (lower g P h d i)
  else {i}

omit [DecidableEq D] [QCode D] in
theorem wanted_main (i : Mask D) : i ∈ wanted g P h d i := by
  unfold wanted
  split <;> simp

omit [DecidableEq D] [QCode D] in
theorem wanted_sub (hj : j ∈ wanted g P h d i) : part j i := by
  unfold wanted at hj
  split at hj
  · rcases mem_insert.mp hj with rfl|h
    · exact fun _ hh => hh
    exact (mem_filter.mp h).2
  rw [mem_singleton] at hj
  subst j
  exact fun _ hh => hh

omit [DecidableEq D] [QCode D] in
theorem wanted_exp (g : Net V E D) (P : Finset E) (h : History E) (d n : ℕ) :
    Expansion (displayed g P h n) id (wanted g P h d) (cap d+1) := by
  refine ⟨?_,fun _ _ => wanted_main _,fun _ _ _ hj => wanted_sub hj⟩
  intro i hi
  unfold wanted
  split
  next ht => exact (card_insert_le ..).trans (Nat.add_le_add_right ht.2 _)
  rw [card_singleton];omega

variable (hh : g.Progress P g.cost h)
include hh
omit [DecidableEq D] [QCode D] in
theorem exposed_small (hn : 0<n) : small (displayed g P h n) id (2*n) := by
  intro d
  let J := col (displayed g P h n) id d
  have hin : J ⊆ g.mentions P h d := fun i hi =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have hw : (∑ _ ∈ J,frac n / 2) ≤ ∑ i ∈ J,g.x P h i/2 :=
    sum_le_sum fun _ hi =>
      div_le_div_of_nonneg_right (mem_filter.mp (mem_filter.mp hi).1).2 (by norm_num)
  have ht := (hw.trans (sum_le_sum_of_subset_of_nonneg hin (fun i hi _ =>
    (half_pos (Net.range_x hh (mem_filter.mp hi).1).1).le))).trans (Net.column hh d)
  rw [sum_const,nsmul_eq_mul,frac] at ht
  have hp : (0:ℚ)<n := by positivity
  field_simp at ht
  have hj : (J.card:ℚ) ≤ 2*n := by linarith
  exact_mod_cast hj

end R67.Badge
