import RP.SF167.VarCutChoice
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era.Season
variable [tune : Precision]
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}


abbrev widePeriods := baseRank
abbrev Shift := Fin baseRank
def side : ℚ := baseRank
def limit : ℕ := baseRank ^ (widePeriods+1)

theorem side_large : 1 < side := by unfold side;exact_mod_cast two_le
theorem side_pos : 0 < side := zero_lt_one.trans side_large
theorem side_scale : tiny * side = 1 := one_div_mul_cancel positive_base.ne'
theorem bound_scale : tiny * (limit:ℚ) = side^widePeriods := by
  unfold limit side
  push_cast
  rw [pow_succ',← mul_assoc,show tiny*(baseRank:ℚ) = 1 from side_scale,one_mul]

def index (s t : ℚ) :=
  if h : 1 ≤ t/s then (exists_nat_pow_near h side_large).choose else 0
def band (s : ℚ) (i : Shift) (t : ℚ) := (index s t+i.val)/baseRank
def broken (s : ℚ) (i : Shift) (t : ℚ) :=
  (index s t+i.val)/baseRank ≠ (index s t+1+i.val)/baseRank

theorem index_bounds (hs : 0 < s) (ht : s ≤ t) :
    s * side^(index s t) ≤ t ∧ t < s * side^(index s t+1) := by
  have hx := (le_div_iff₀ hs).mpr (show 1*s ≤ t by simpa using ht)
  have he := (exists_nat_pow_near hx side_large).choose_spec
  rw [index,dite_eq_left hx]
  exact ⟨by rw [mul_comm]; exact (le_div_iff₀ hs).mp he.1,
    by rw [mul_comm]; exact (div_lt_iff₀ hs).mp he.2⟩

variable {x₀ y₀ : ℚ}

theorem band_equal (hs : 0 < s) (hx : s ≤ x₀) (hy : s ≤ y₀) {i : Shift}
    (h : band s i x₀ = band s i y₀) : x₀ ≤ side^widePeriods*y₀ := by
  have he : index s x₀ + 1 ≤ index s y₀ + widePeriods := by
    have hi := i.isLt
    change i.val < baseRank at hi
    unfold band at h
    have h₁ := Nat.mod_add_div (index s x₀ + i.val) baseRank
    have h₂ := Nat.mod_add_div (index s y₀ + i.val) baseRank
    rw [h] at h₁
    have h₃ := Nat.mod_lt (index s x₀+i.val) base_pos
    unfold widePeriods
    omega
  calc
    _ ≤ s * side^(index s x₀+1) := (index_bounds hs hx).2.le
    _ ≤ s * side^(index s y₀+widePeriods) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ side_large.le he) hs.le
    _ = side^widePeriods*(s*side^(index s y₀)) := by rw [pow_add];ring
    _ ≤ side^widePeriods*y₀ := mul_le_mul_of_nonneg_left (index_bounds hs hy).1
      (pow_nonneg side_pos.le _)

theorem band_near (hs : 0 < s) (hx : s ≤ x₀)
    (hle : x₀ ≤ y₀) (hu : y₀ ≤ side*x₀) {i : Shift} (hg : ¬ broken s i x₀) :
    band s i x₀ = band s i y₀ := by
  obtain ⟨h1,h2⟩ := index_bounds hs hx
  obtain ⟨h3,h4⟩ := index_bounds hs (hx.trans hle)
  have h5 : index s x₀ ≤ index s y₀ := by
    by_contra! hn
    have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ side_large.le
      (show index s y₀+1 ≤ index s x₀ from hn)) hs.le
    linarith only [h6,h1,h4,hle]
  have h6 : index s y₀ ≤ index s x₀+1 := by
    by_contra! hn
    have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ side_large.le
      (show index s x₀+1+1 ≤ index s y₀ from hn)) hs.le
    rw [pow_succ] at h7
    linarith only [h7,h3,hu,mul_lt_mul_of_pos_left h2 side_pos]
  unfold broken at hg
  unfold band
  have hi := i.isLt
  change i.val < baseRank at hi
  rcases (show index s y₀=index s x₀ ∨ index s y₀=index s x₀+1 by omega) with ht|ht
  · rw [ht]
  rw [ht];exact not_not.mp hg

theorem one_break (s t : ℚ) :
    ((univ : Finset Shift).filter (fun i => broken s i t)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  apply Fin.ext
  exact Parcel.only_shift i.isLt j.isLt (a:=index s t) (b:=index s t+1)
    (by omega) le_rfl (mem_filter.mp hi).2 (mem_filter.mp hj).2

end Era.Season
end
end R67
