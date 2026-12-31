import BOne.SevenLayout

/-! Integer counts before absorption of polynomial factors. The
unshifted term is included, and the same-coordinate labels have
their own (smaller) denominator in the inverse moment. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 83886080
namespace BOne.Seven
open Finset

def overhead (k : ℕ) := 2*(2+(width*k+1)^56)

theorem expand_price (I X T : Type) [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype T] [Nonempty T] (p : Bool) (k : ℕ) :
    price I X T p k * Fintype.card T * (Fintype.card (Tail X):ℝ) =
      1 + Fintype.card (Tail X) * budget true p k +
      ((Fintype.card I:ℝ)+1)^56 * budget false p k * Fintype.card T * Fintype.card (Tail X) := by
  have ht : 0 < (Fintype.card T:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hx : 0 < (Fintype.card (Tail X):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold price
  field_simp

variable {I X T G : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [AddCommGroup T] [AddCommGroup G] [Fintype T] [Fintype G] {k : ℕ}
  (E : G ≃+ T × Tail X)

include E in
theorem total_eq : Fintype.card G = Fintype.card T * Fintype.card (Tail X) :=
  (Fintype.card_congr E.toEquiv).trans (Fintype.card_prod _ _)

private theorem decrease (k n : ℕ) {N : ℕ} (hn : N ≤ 2^(n*(21*k))) :
    (N:ℝ) * ((2:ℝ)^(-(n:ℤ)))^(21*k) ≤ 1 := by
  have he : (N:ℝ) ≤ (2:ℝ)^(n*(21*k)) := by exact_mod_cast hn
  rw [zpow_neg,zpow_natCast,inv_pow,←pow_mul,←div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr he

include E in
omit [DecidableEq I] in
theorem minus (hN : Fintype.card I = width*k)
    (hx : Fintype.card (Tail X) ≤ 2^(3247049*(21*k)))
    (hg : Fintype.card G ≤ 2^(3711739*(21*k))) :
    2 * price I X T false k * (Fintype.card G:ℝ) ≤ overhead k := by
  have ha : (Fintype.card (Tail X):ℝ) * budget true false k ≤ 1 :=
    decrease k 3247049 hx
  have hb : (Fintype.card G:ℝ) * budget false false k ≤ 1 := decrease k 3711739 hg
  have hc : (Fintype.card T : ℝ)*Fintype.card (Tail X) = Fintype.card G := by
    exact_mod_cast (total_eq E).symm
  have hd := expand_price I X T false k
  let h := ((Fintype.card I:ℝ)+1)^56
  have hh : ((Fintype.card I:ℝ)+1)^56 * budget false false k * Fintype.card T *
      Fintype.card (Tail X) ≤ h := by
    rw [mul_assoc _ (Fintype.card T:ℝ),hc,mul_assoc,mul_comm (budget ..)]
    exact mul_le_of_le_one_right (by positivity) hb
  have he : (overhead k:ℝ) = 2*(2+h) := by unfold overhead h;rw [hN];push_cast;rfl
  rw [he,←hc,←mul_assoc _ (Fintype.card T:ℝ),mul_assoc 2,mul_assoc 2,hd]
  linarith only [ha,hh]

omit [DecidableEq I] in
theorem plus (hN : Fintype.card I = width*k) :
    2 * price I X T true k ≤ (overhead k:ℝ) * (2:ℝ)^(4376540*(21*k)) := by
  have h₁ : (1:ℝ) ≤ Fintype.card T := by exact_mod_cast (Fintype.card_pos (α:=T))
  have h₂ : (1:ℝ) ≤ Fintype.card (Tail X) := by exact_mod_cast (Fintype.card_pos (α:=Tail X))
  let c := (2:ℝ)^(4376540*(21*k))
  have hc : 1 ≤ c := one_le_pow₀ (by norm_num)
  have ha : budget true true k ≤ c := by
    change ((2:ℝ)^((4061845:ℕ):ℤ))^(21*k) ≤ _
    rw [zpow_natCast,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by decide : 4061845 ≤ 4376540))
  have hb : budget false true k = c := by
    change ((2:ℝ)^((4376540:ℕ):ℤ))^(21*k) = _
    rw [zpow_natCast,←pow_mul]
  have hdiv : (1 / (Fintype.card (Tail X):ℝ) + budget true true k) / Fintype.card T ≤ c+c := by
    refine (div_le_self ?_ h₁).trans (add_le_add ((div_le_self (by norm_num) h₂).trans hc) ha)
    exact add_nonneg (by positivity) (budget_pos ..).le
  unfold price overhead
  rw [hb,hN]
  push_cast
  change _ ≤ _ * c
  linarith only [hdiv]

theorem table_limits [Nonempty I] [DecidableEq T] (hk : 0 < k)
    (hN : Fintype.card I = width*k)
    (hx : Fintype.card (Tail X) ≤ 2^(3247049*(21*k)))
    (hg : Fintype.card G ≤ 2^(3711739*(21*k))) :
    ∃ D : Seeds I X T k,
      views (plan D E) ≤ 2^Fintype.card (I × S) * (overhead k * Fintype.card T) ∧
      holes (plan D E) ≤ overhead k * 2^(4376540*(21*k)) * Fintype.card T * Fintype.card G := by
  obtain ⟨D,hD⟩ := choice (X:=X) (T:=T) hk hN
  refine ⟨D,?_⟩
  have ha := minus (I:=I) E hN hx hg
  have hb := plus (T:=T) (X:=X) hN
  constructor
  · have e : (views (plan D E):ℝ) ≤ (2:ℝ)^Fintype.card (I × S) * (overhead k * (Fintype.card T:ℝ)) := by
      rw [views_eq,mul_right_comm (score D false)]
      gcongr
      exact (mul_le_mul_of_nonneg_right (hD false) (Nat.cast_nonneg _)).trans ha
    exact_mod_cast e
  · have e : (holes (plan D E):ℝ) ≤
        (overhead k:ℝ) * (2:ℝ)^(4376540*(21*k)) * Fintype.card T * Fintype.card G := by
      rw [holes_eq]
      gcongr
      exact (hD true).trans hb
    exact_mod_cast e

end BOne.Seven
