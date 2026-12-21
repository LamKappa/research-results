import Word3.OrbitEstimate
import Word3.OrbitMatrix

/-!
The same design controls both signs, including the zero displacement.
Each label is assigned a uniform layout independently. The position shift
is one linear map, shared by all labels and all tested displacements.
-/
noncomputable section
set_option synthInstance.maxSize 512
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped BigOperators Classical

abbrev Binary (m : ℕ) := Fin m → ZMod 2
abbrev ShiftBits (k : ℕ) := Binary (130560*k)
abbrev Tag (k : ℕ) := Binary (39328*k)
abbrev Code (G : Type*) (k : ℕ) := Fin (130560*k) → G → Slot
abbrev Design (G : Type*) [Fintype G] (k : ℕ) := Code G k × (Tag k → Layout G k)

theorem binary_card (m : ℕ) : Fintype.card (Binary m) = 2 ^ m := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem avg_exception {A : Type*} [Fintype A] [Nonempty A] (x : A)
    (f : A → ℝ) {m d : ℝ} (hm : f x ≤ m) (hd : ∀ y, y ≠ x → f y ≤ d)
    (h : 0 ≤ d) : (𝔼 y, f y) ≤ m / Fintype.card A + d := by
  have hh (y : A) : f y ≤ flag (y=x)*m + d := by
    by_cases hy : y=x
    · subst y
      simpa using hm.trans (le_add_of_nonneg_right h)
    · simpa [hy] using hd y hy
  refine (avg_mono hh).trans ?_
  rw [expect_add_distrib,←expect_mul,avg_eq,Fintype.expect_const]
  exact le_of_eq (by ring)

variable {G : Type*} [Fintype G] [DecidableEq G] {k : ℕ}

def displacement (D : Design G k) (y : ShiftBits k) : G → Slot := matrix D.1 y

def moment (a : ℝ) (D : Design G k) : ℝ :=
  𝔼 t : Tag k, 𝔼 u : Tag k, 𝔼 y : ShiftBits k,
    a ^ J (D.2 t) (D.2 u) (displacement D y)

omit [DecidableEq G] in
theorem moment_nonneg {a : ℝ} (ha : 0 ≤ a) (D : Design G k) : 0 ≤ moment a D :=
  avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => pow_nonneg ha _

theorem design_average [Nonempty (Layout G k)]
    {a b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hsame : ∀ s : Layout G k, (𝔼 r : G → Slot, a ^ J s s r) ≤ b)
    (hdiff : ∀ (s : Layout G k) (r : G → Slot), (𝔼 u : Layout G k, a ^ J s u r) ≤ d) :
    (𝔼 D : Design G k, moment a D) ≤
      (1 / 2^(130560*k) + b) / 2^(39328*k) + d := by
  unfold moment
  rw [expect_comm]
  apply avg_bound
  intro t
  rw [expect_comm]
  rw [← show (Fintype.card (Tag k):ℝ) = 2^(39328*k) by rw [binary_card]; push_cast; rfl]
  apply avg_exception t _ _ _ hd
  · rw [avg_pair,expect_comm]
    apply avg_bound
    intro L
    rw [expect_comm]
    rw [← show (Fintype.card (ShiftBits k):ℝ) = 2^(130560*k) by rw [binary_card]; push_cast; rfl]
    apply avg_exception 0 _ _ _ hb
    · simp [displacement,J,cross_identity]
    · intro y hy
      change (𝔼 R : Code G k, a ^ J (L t) (L t) (matrix R y)) ≤ _
      rw [matrix_average y hy (fun r : G → Slot => a ^ J (L t) (L t) r)]
      exact hsame (L t)
  · intro u hu
    rw [avg_pair]
    apply avg_bound
    intro R
    rw [expect_comm]
    apply avg_bound
    intro y
    change (𝔼 L : Tag k → Layout G k, a ^ J (L t) (L u) (matrix R y)) ≤ _
    rw [avg_two hu (fun s v : Layout G k => a ^ J s v (matrix R y))]
    exact avg_bound fun s => hdiff s _

def overhead (k : ℕ) : ℝ := (192632*(k:ℝ)+1)^14 + 2

theorem overhead_pos (k : ℕ) : 0 < overhead k := by unfold overhead; positivity

theorem inverse_average [Nonempty G] (hk : 0 < k) (hN : Fintype.card G = 192632*k) :
    (𝔼 D : Design G k, moment (1/2) D) ≤ overhead k / 2^(169888*k) := by
  let _ : Nonempty (Layout G k) := hist_exists _ ((counts_sum k).trans hN.symm)
  have hh := design_average (G:=G) (k:=k) (a:=1/2)
    (b:=1/2^(130560*k)) (d:=((Fintype.card G:ℝ)+1)^14 * (1/2^(169888*k)))
    (by positivity) (by positivity) (fun s =>
      (same_label s _ _ (by norm_num) same_low_avg).trans
        (by rw [hN]; exact same_saving k)) (distinct_low hk hN)
  refine hh.trans_eq ?_
  rw [hN]
  push_cast
  unfold overhead
  rw [show 169888*k = 130560*k + 39328*k by ring, pow_add]
  ring

theorem positive_average [Nonempty G] (hk : 0 < k) (hN : Fintype.card G = 192632*k) :
    (𝔼 D : Design G k, moment 2 D) ≤ overhead k * (5/2) ^ (192632*k) := by
  let _ : Nonempty (Layout G k) := hist_exists _ ((counts_sum k).trans hN.symm)
  have hh := design_average (G:=G) (k:=k) (a:=2)
    (b:=(5/2)^Fintype.card G)
    (d:=((Fintype.card G:ℝ)+1)^14 * (5/2) ^ Fintype.card G)
    (by positivity) (by positivity) (fun s => same_label s _ _ (by norm_num) same_high_avg)
    (distinct_high hk hN)
  refine hh.trans ?_
  rw [hN]
  push_cast
  unfold overhead
  have hm := one_le_pow₀ (n:=130560*k) (by norm_num : (1:ℝ) ≤ 2)
  have hs := one_le_pow₀ (n:=39328*k) (by norm_num : (1:ℝ) ≤ 2)
  have hu := one_le_pow₀ (n:=192632*k) (by norm_num : (1:ℝ) ≤ 5/2)
  have hl : 1 / (2:ℝ)^(130560*k) ≤ 1 := (div_le_one (by positivity)).mpr hm
  have hd : (1 / 2^(130560*k) + (5/2:ℝ)^(192632*k))/2^(39328*k) ≤
      1/2^(130560*k)+(5/2)^(192632*k) := div_le_self (by positivity) hs
  linarith only [hl,hu,hd]

end Word3.Orbit
