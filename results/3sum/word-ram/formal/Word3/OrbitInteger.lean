import Word3.OrbitSelection

/-!
A natural-number comparison suffices for conditional selection. False
represents the inverse moment (base 1/2) and true the forward (base 2).
All denominators are the same across trials for a given sign.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Orbit.Shifts
open Finset
open scoped Classical BigOperators

def base (b : Bool) : ℝ := if b then 2 else 1/2
def denom (b : Bool) (u : ℕ) : ℕ := if b then 1 else 2^u
def value (b : Bool) (u j : ℕ) : ℕ := if b then 2^j else 2^(u-j)

theorem base_pos (b : Bool) : 0 < base b := by cases b <;> norm_num [base]
theorem denom_pos (b : Bool) (u : ℕ) : 0 < denom b u := by unfold denom; split <;> positivity

theorem value_real (b : Bool) {u j : ℕ} (h : j ≤ u) :
    (value b u j:ℝ) = denom b u * base b ^ j := by
  cases b
  · simp only [value,denom,base,Bool.false_eq_true,ite_false,Nat.cast_pow,Nat.cast_ofNat,
      div_pow,one_pow,←mul_div_assoc,mul_one]
    rw [eq_div_iff (by positivity), ←pow_add,Nat.sub_add_cancel h]
  · simp [value,denom,base]

theorem value_upper (b : Bool) {u j : ℕ} (h : j ≤ u) : value b u j ≤ 2^u := by
  unfold value
  split <;> apply Nat.pow_le_pow_right (by decide) <;> omega

theorem budget_unit (b : Bool) (n : ℕ) : (denom b n:ℝ) * (1+base b)^n = 3^n := by
  cases b
  · simp only [denom,base,Bool.false_eq_true,ite_false,Nat.cast_pow,Nat.cast_ofNat]
    rw [←mul_pow,show (2:ℝ) * (1+1/2) = 3 by norm_num]
  · simp [base,denom,show (1:ℝ)+2=3 by norm_num]

variable {G I : Type*} [Fintype G] [Fintype I] {k n : ℕ} (D : Design G k) (b : Bool)

theorem count_le (s : Shift k) (t : Tag k) : localCount D s t ≤ 4 * Fintype.card G := by
  unfold localCount J
  exact (sum_le_card_nsmul univ _ 4 (fun _ _ => (cross_le _ _ _).trans (by decide))).trans_eq
    (by rw [card_univ, smul_eq_mul,mul_comm])

theorem weight_le (g : Binary n) : weight g ≤ n := by
  unfold weight
  exact (sum_le_card_nsmul univ _ 1 (fun _ _ => by split <;> decide)).trans_eq
    (by rw [card_univ,Fintype.card_fin,smul_eq_mul,mul_one])

def scale (G : Type*) [Fintype G] (k : ℕ) :=
  Fintype.card (Shift k) * Fintype.card (Tag k) * denom b (4*Fintype.card G)

theorem scale_pos (G : Type*) [Fintype G] (k : ℕ) : 0 < scale b G k :=
  Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) (denom_pos b _)

def component (s : Shift k) :=
  ∑ t : Tag k, value b (4 * Fintype.card G) (localCount D s t)

def prior := ∑ s : Shift k, component D b s

def resolved (s : Shift k) := Fintype.card (Shift k) * component D b s

theorem component_real (s : Shift k) : (component D b s : ℝ) =
    Fintype.card (Tag k) * (denom b (4 * Fintype.card G):ℝ) * localCost D (base b) s := by
  unfold component localCost
  rw [Nat.cast_sum]
  simp_rw [value_real b (count_le D s _)]
  rw [←mul_sum,←Fintype.card_mul_expect]
  ring

theorem prior_real : (prior D b:ℝ) = scale b G k * moment (base b) D := by
  unfold prior scale
  rw [Nat.cast_sum]
  simp_rw [component_real]
  rw [←mul_sum,←Fintype.card_mul_expect,local_average]
  push_cast
  ring

theorem prior_pos : 0 < prior D b := by
  apply (Nat.cast_pos (α:=ℝ)).mp
  rw [prior_real]
  exact mul_pos (Nat.cast_pos.mpr (scale_pos _ _ _)) (moment_positive D _ (base_pos _))

theorem resolved_real (s : Shift k) :
    (resolved D b s:ℝ) = scale b G k * localCost D (base b) s := by
  unfold resolved scale
  rw [Nat.cast_mul,component_real]
  push_cast
  ring

def termNat (S : Chosen I n) (R : Rows I n k) (g : Binary n) (i : I) : ℕ :=
  if settled S i g then resolved D b (matrix (R i) g) else prior D b

def estimateNat (S : Chosen I n) (R : Rows I n k) : ℕ :=
  ∑ g ∈ univ.erase (0:Binary n), value b n (weight g) * ∏ i, termNat D b S R g i

omit [Fintype I] in
theorem termNat_real (S : Chosen I n) (R : Rows I n k) (g : Binary n) (i : I) :
    (termNat D b S R g i:ℝ) = scale b G k * term D (base b) S R g i := by
  unfold termNat term
  split
  · exact resolved_real _ _ _
  · exact prior_real _ _

theorem estimateNat_real (S : Chosen I n) (R : Rows I n k) :
    (estimateNat D b S R:ℝ) =
    (denom b n:ℝ) * (scale b G k:ℝ) ^ Fintype.card I * estimate D (base b) S R := by
  unfold estimateNat estimate
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro g _
  rw [Nat.cast_mul,Nat.cast_prod,value_real b (weight_le g)]
  simp_rw [termNat_real]
  rw [prod_mul_distrib,prod_const,card_univ]
  ring

end Word3.Orbit.Shifts
