import ST.Decision
import ST.Tax
/-! An active discount owns six kinds of edge copies. The current
number of ordinary users can have dropped since insertion. -/
namespace ST.Deal
open Local
inductive Lane where
  | p | q | l | r | x | u
  deriving DecidableEq, Repr

namespace Lane

def unit (d t m : ℕ) : Lane → Field → ℚ
  | .p,.p | .q,.q => 1
  | .l,.l | .r,.r | .x,.x | .u,.u => inv t
  | .l,.l' | .r,.r' => inv (t-1)
  | .r,.z => cap t
  | .x,.x' | .u,.u' => inv m
  | .r,.tax => tax d t
  | _,_ => 0

noncomputable def record (j : Lane) (d t m : ℕ) : Book := fun i => (unit d t m j i : ℝ)

def core : Lane → ℕ
  | .p => 2
  | .q => 1
  | .l => 3
  | .r => 2
  | .x => 1
  | .u => 1

def charge (d t : ℕ) : Lane → ℚ
  | .r => delta d t
  | _ => 0

def Proper (j : Lane) (t m : ℕ) : Prop :=
  j.core ≤ t ∧ 1 ≤ m ∧ m ≤ t ∧ ((j = .p ∨ j = .q) → j.core = t)

theorem core_pos (j : Lane) : 1 ≤ j.core := by cases j <;> decide

theorem Proper.pos {j : Lane} {t m} (h : j.Proper t m) : 1 ≤ t := h.2.1.trans h.2.2.1

theorem charge_nn (d t) (j : Lane) : 0 ≤ charge d t j := by
  cases j <;> first | exact le_refl _ | exact delta_nn ..

theorem tax_total {j : Lane} {t m} (h : j.Proper t m) (d : ℕ) :
    (↑(t-j.core:ℕ):ℚ) * charge d t j = unit d t m j .tax := by
  cases j <;> simp [unit,charge,core,tax_delta]

theorem record_sound {j : Lane} {t m} (h : j.Proper t m) (d : ℕ) :
    Sound (j.record d t m) := by
  have hn : (0:ℝ) ≤ (inv t : ℝ) := by exact_mod_cast inv_nn t
  have hm : (inv t:ℝ) ≤ (inv m:ℝ) := by exact_mod_cast inv_le h.2.1 h.2.2.1
  have ht : (0:ℝ) ≤ (tax d t:ℝ) := by exact_mod_cast tax_nn d t
  have k : 2 ≤ t → (inv t:ℝ) ≤ (inv (t-1):ℝ) := by
    intro a;exact_mod_cast inv_le (by omega : 1 ≤ t-1) (by omega : t-1 ≤ t)
  have p := h.1
  cases j <;> simp only [core] at p <;> constructor <;>
    simp only [record,g,gr,alpha,unit,Rat.cast_one,Rat.cast_zero] <;> first | linarith | linarith [k (by omega)]

theorem credit_le {j : Lane} {t m} (h : j.Proper t m) (d : ℕ) :
    g (j.record d t m) ≤ KSum.H t - 1 := by
  have a := KSum.one_le_H (show 0 < t from h.pos)
  by_cases u : j = .l
  · subst j
    have tt : 3 ≤ t := h.1
    have s := KSum.H_mono (show 2 ≤ t by omega)
    have e : (inv (t-1):ℝ) ≤ (inv 2:ℝ) := by
      exact_mod_cast inv_le (by decide : 1≤2) (show 2≤t-1 by omega)
    have z : (0:ℝ) ≤ (inv t:ℝ) := by exact_mod_cast inv_nn t
    simp only [g,record,unit]
    rw [show (inv 2:ℝ) = 1/2 by norm_num [inv]] at e
    norm_num [KSum.H] at s
    linarith
  cases j <;> first | contradiction | simp [g,record,unit];linarith

end Lane

noncomputable def many {E : Type} (s : Finset E) (c : E → ℝ) (u : E → Book) :
    Book := fun i => ∑ e ∈ s, u e i * c e

variable {E : Type} {s : Finset E} {c : E → ℝ} {u : E → Book}

theorem many_sound (hc : ∀ e ∈ s, 0 ≤ c e) (b : ∀ e ∈ s, Sound (u e)) :
    Sound (many s c u) := by
  constructor
  · simp only [g,many,←Finset.sum_sub_distrib,←sub_mul]
    exact Finset.sum_nonneg fun e he => mul_nonneg (b e he).ga (hc e he)
  · simp only [gr,many,←Finset.sum_sub_distrib,←sub_mul]
    exact Finset.sum_nonneg fun e he => mul_nonneg (b e he).gb (hc e he)
  · exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (b e he).xm (hc e he)
  · exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (b e he).um (hc e he)
  · exact Finset.sum_nonneg fun e he => mul_nonneg (b e he).tax (hc e he)
  · have eq : alpha (many s c u) = ∑ e ∈ s, alpha (u e)*c e := by
      simp only [alpha,many,add_mul,Finset.sum_add_distrib,div_eq_mul_inv,
        Finset.sum_mul,mul_right_comm]
    rw [eq];exact Finset.sum_nonneg fun e he => mul_nonneg (b e he).a (hc e he)
  exact Finset.sum_nonneg fun e he => mul_nonneg (b e he).l (hc e he)

theorem benefit_many (s : Finset E) (c : E → ℝ) (u : E → Book) (z : Source) :
    benefit (many s c u) z = ∑ e ∈ s, benefit (u e) z * c e := by
  cases z <;> simp only [benefit,many,g,gr,slip,M0,N0,alpha,back,turn,zero_mul,
    div_eq_mul_inv,add_mul,sub_mul,Finset.sum_const_zero,Finset.sum_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_right_comm]
end ST.Deal
