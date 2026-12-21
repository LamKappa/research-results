import Word3.OrbitDesign
import Mathlib.Algebra.BigOperators.Field

/-!
Physical words, the position action, and simultaneous selection of one
code and one family of layouts, controlling loss to stabilizers and both
moments. The same code is used for all source/target pairs.
-/
noncomputable section
set_option synthInstance.maxSize 512
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped BigOperators Classical

abbrev Nibble := Slot → Bool
abbrev Word (G : Type*) := G → Nibble

theorem nibble_card : Fintype.card Nibble = 16 := by
  rw [Fintype.card_fun, Fintype.card_bool,card_slot]
  rfl

theorem flag_all {I : Type*} [Fintype I] (p : I → Prop) :
    flag (∀ i,p i) = ∏ i, flag (p i) := by
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [flag_no h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (flag_no hi)).symm

theorem fixed_average : (𝔼 r : Slot, 𝔼 w : Nibble, flag (fixed w r)) = 7/16 := by
  simp only [avg_flag, nibble_card]
  rw [Fintype.expect_eq_sum_div_card,←sum_div,card_slot,←Nat.cast_sum,fixed_sum]
  norm_num

variable {G : Type*} {k : ℕ}

def translate (r : G → Slot) (w : Word G) : Word G := fun g i => w g (r g + i)

def move (R : Code G k) (y : ShiftBits k) (w : Word G) : Word G :=
  translate (matrix R y) w

theorem translate_add (r s : G → Slot) (w : Word G) :
    translate (r+s) w = translate r (translate s w) := by
  funext g i
  simp only [translate,Pi.add_apply,add_comm (r g) (s g),add_assoc]

theorem move_add (R : Code G k) (y z : ShiftBits k) (w : Word G) :
    move R (y+z) w = move R y (move R z w) := by
  rw [move,map_add,translate_add]
  rfl

@[simp] theorem move_zero (R : Code G k) (w : Word G) : move R 0 w = w := by
  funext g i
  simp [move,translate]

def Free (R : Code G k) (w : Word G) : Prop :=
  ∀ y : ShiftBits k, move R y w = w → y = 0

theorem Free.inj {R : Code G k} {w : Word G} (h : Free R w) :
    Function.Injective (fun y => move R y w) := by
  intro y z he
  apply sub_eq_zero.mp
  apply h
  change move R y w = move R z w at he
  rw [sub_eq_neg_add,move_add,he,←move_add,neg_add_cancel,move_zero]

theorem Free.translated {R : Code G k} {w : Word G} (h : Free R w) (z : ShiftBits k) :
    Free R (move R z w) := by
  intro y he
  rw [←move_add] at he
  exact add_right_cancel (b:=z) (show y + z = 0 + z by simpa using h.inj he)

variable [Fintype G] [DecidableEq G]

def nonfree (R : Code G k) : ℝ := 𝔼 w : Word G, flag (¬Free R w)

theorem translated_average :
    (𝔼 r : G → Slot, 𝔼 w : Word G, flag (translate r w = w)) =
      (7/16:ℝ) ^ Fintype.card G := by
  have he (r : G → Slot) (w : Word G) :
      flag (translate r w = w) = ∏ g, flag (fixed (w g) (r g)) := by
    rw [← flag_all]
    congr 1
    exact propext (by simp only [translate,funext_iff,fixed])
  simp only [he]
  have hl (r : G → Slot) := avg_prod (fun g w => flag (fixed w (r g)))
  rw [avg_congr hl,avg_prod (fun (_:G) r => 𝔼 w : Nibble, flag (fixed w r))]
  simp only [fixed_average,prod_const,card_univ]

theorem nonfree_average (hk : 0 < k) (hN : Fintype.card G = 192632*k) :
    (𝔼 R : Code G k, nonfree R) ≤ 1 / 15360000 := by
  let f (R : Code G k) (w : Word G) (y : ShiftBits k) :=
    flag (y ≠ 0) * flag (move R y w = w)
  have hub (R : Code G k) (w : Word G) : flag (¬Free R w) ≤ ∑ y, f R w y := by
    have h0 (y : ShiftBits k) (_ : y ∈ univ) : 0 ≤ f R w y :=
      mul_nonneg (flag_nonneg _) (flag_nonneg _)
    by_cases h : Free R w
    · rw [flag_no (not_not.mpr h)]
      exact sum_nonneg h0
    · rw [flag_yes h]
      unfold Free at h
      push Not at h
      obtain ⟨y,he,hy⟩ := h
      simpa [f,he,hy] using (single_le_sum h0 (mem_univ y))
  have hlocal (y : ShiftBits k) :
      (𝔼 R : Code G k, 𝔼 w : Word G, f R w y) ≤ (7/16:ℝ) ^ Fintype.card G := by
    by_cases hy : y = 0
    · simp only [f,hy,ne_eq,not_true_eq_false,flag_no,not_false_eq_true,zero_mul,expect_const_zero]
      positivity
    · simp only [f,flag_yes hy,one_mul,move]
      rw [matrix_average y hy (fun r : G → Slot =>
        𝔼 w : Word G, flag (translate r w = w)),translated_average]
  unfold nonfree
  refine (avg_mono fun R => avg_mono (hub R)).trans ?_
  simp only [expect_sum_comm]
  refine (sum_le_sum (fun y _ => hlocal y)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,binary_card,hN]
  push_cast
  exact nonfree_rate hk


def GoodDesign (D : Design G k) : Prop :=
  nonfree D.1 ≤ 1/5120000 ∧
  moment (1/2) D ≤ 3 * (overhead k / 2^(169888*k)) ∧
  moment 2 D ≤ 3 * (overhead k * (5/2)^(192632*k))

/-- One fixed code and family of layouts simultaneously suffice. -/
theorem choose_design [Nonempty G] (hk : 0 < k) (hN : Fintype.card G = 192632*k) :
    ∃ D : Design G k, GoodDesign D := by
  let _ : Nonempty (Layout G k) := hist_exists _ ((counts_sum k).trans hN.symm)
  let a : ℝ := overhead k / 2^(169888*k)
  let b : ℝ := overhead k * (5/2)^(192632*k)
  have hp := overhead_pos k
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  let f (D : Design G k) :=
    15360000 * nonfree D.1 + moment (1/2) D / a + moment 2 D / b
  have hm : (𝔼 D : Design G k, nonfree D.1) ≤ 1 / 15360000 := by
    rw [avg_pair]
    simp only [Fintype.expect_const]
    exact nonfree_average hk hN
  have he : (𝔼 D, f D) ≤ 3 := by
    unfold f
    rw [expect_add_distrib,expect_add_distrib,←mul_expect,←expect_div,←expect_div]
    have h1 : (𝔼 D : Design G k, moment (1/2) D) / a ≤ 1 :=
      (div_le_one ha).mpr (inverse_average hk hN)
    have h2 : (𝔼 D : Design G k, moment 2 D) / b ≤ 1 :=
      (div_le_one hb).mpr (positive_average hk hN)
    linarith only [hm,h1,h2]
  obtain ⟨D,_,hD⟩ := exists_le_of_expect_le univ_nonempty he
  unfold f at hD
  have h0 : 0 ≤ nonfree D.1 := avg_nonneg fun _ => flag_nonneg _
  have h1 := div_nonneg (moment_nonneg (a:=1/2) (by norm_num) D) ha.le
  have h2 := div_nonneg (moment_nonneg (a:=2) (by norm_num) D) hb.le
  refine ⟨D, ?_, ?_, ?_⟩
  · linarith only [hD,h1,h2]
  · exact (div_le_iff₀ ha).mp (by linarith only [hD,h0,h2])
  · exact (div_le_iff₀ hb).mp (by linarith only [hD,h0,h1])

end Word3.Orbit
