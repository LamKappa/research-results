import DD.Late.Caps
import DD.Budget.Region
/-! Pricing a direct leaf next to a two-leaf arm. A common secant
minorant suffices even below mass two; no Jensen equality is needed. -/
namespace DD.Late
open Price Finset Clock Budget
noncomputable section

def tangentPrice := δ*(Price.cut+1/2)
theorem tangent_pos : 0 ≤ tangentPrice :=
  mul_nonneg δ_pos.le (add_nonneg cut_pos.le (by norm_num))

theorem uniform_secant {a b : ℝ} (pa : 0 < a) (ab : a ≤ b) (hi : b ≤ 2) :
    tangentPrice*(b-a) ≤ I a-I b := by
  have pb := pa.trans_le ab
  have r : 0 ≤ b-a := sub_nonneg.mpr ab
  have z : δ ≤ I b := I_two.ge.trans (I_decreasing pb hi)
  have le : a*(Price.cut+1/2) ≤ b*Price.cut+1 :=
    by linarith [mul_le_mul_of_nonneg_right ab cut_pos.le]
  have step' := mul_le_mul_of_nonneg_left z
    (mul_nonneg pa.le (add_nonneg cut_pos.le (by norm_num : (0:ℝ) ≤ 1/2)))
  have prod : a*tangentPrice ≤ (b*Price.cut+1)*I b := by
    rw [tangentPrice]
    linarith [mul_le_mul_of_nonneg_right le (mass_nonneg pb)]
  have t := tangent b a Price.cut
  have p : a * I a = decay a Price.cut := by rw [Price.I,mul_div_cancel₀ _ pa.ne']
  have q : b * I b = decay b Price.cut := by rw [Price.I,mul_div_cancel₀ _ pb.ne']
  rw [←p,←q] at t
  apply le_of_mul_le_mul_left _ pa
  linarith only [t,mul_le_mul_of_nonneg_right prod r]

theorem lower_price {a : ℝ} (pa : 0 < a) (hi : a ≤ 2) :
    δ+tangentPrice*(2-a) ≤ I a := by
  have z := uniform_secant pa hi le_rfl
  rw [I_two] at z;linarith

theorem theta_max {m : ℝ} (h : 2 ≤ m) (p : m ≤ 3) :
    θ m ≤ 3-m := by
  rcases le_total m (5/2) with z|z
  · linarith [θ_front h z]
  · linarith [θ_back z p]

variable {V ι : Type} [DecidableEq V] {A : World V ι} {a b c : V}

theorem pair_mu (ha : a ∈ A.U) (hb : b ∈ A.U) :
    1 ≤ A.μ {a,b} ∧ A.μ {a,b} ≤ 2 := by
  have e := mu_pair A.rates.toCover ha hb
  have t := pair_bounds A.rates.toCover ha hb
  change _ ≤ mu A.J A.G A.x {a,b} ∧ mu A.J A.G A.x {a,b} ≤ _
  constructor <;> linarith

theorem light_pair (ha : a ∈ A.U) (hb : b ∈ A.U) :
    Δ (A.μ {a,b}) = I (A.μ {a,b}) - δ := by
  obtain ⟨l,h⟩ := pair_mu ha hb
  exact max_eq_right (sub_nonneg.mpr (I_two.ge.trans (I_decreasing (zero_lt_one.trans_le l) h)))

theorem triple_rate (ha : a ∈ A.U) (hb : b ∈ A.U) (hc : c ∈ A.U) :
    A.μ {a,b}+A.μ {a,c}+A.μ {b,c} ≤ 3 + A.μ {a,b,c} - max 0 (2-A.μ {a,b,c}) := by
  have q := triple_count A.rates.toCover ha hb hc
  have r := A.rates.rows {a,b,c} (by simp [insert_subset_iff,ha,hb,hc]) (insert_nonempty ..)
  have k := (intensity_bounds A.rates.toCover (B:={a,b,c}) (insert_nonempty ..)
    (by simp [insert_subset_iff,ha,hb,hc])).1
  have t : max 0 (2-mu A.J A.G A.x {a,b,c}) ≤ sigma A.J A.G A.x {a,b,c} :=
    max_le k (by linarith)
  unfold World.μ
  unfold three at q
  linarith only [t,q,mu_pair A.rates.toCover ha hb,mu_pair A.rates.toCover ha hc,
    mu_pair A.rates.toCover hb hc]

theorem triple_rebate (ha : a ∈ A.U) (hb : b ∈ A.U) (hc : c ∈ A.U) :
    let M := A.μ {a,b,c}
    19/1000 * θ M ≤ 2/3 *
       (I (A.μ {a,b}) + I (A.μ {a,c}) - 2*max (I M) δ + Δ (A.μ {b,c})) := by
  intro M
  rw [light_pair hb hc]
  have c1 := pair_mu ha hb
  have c2 := pair_mu ha hc
  have c3 := pair_mu hb hc
  have l1 := zero_lt_one.trans_le c1.1
  have l2 := zero_lt_one.trans_le c2.1
  have l3 := zero_lt_one.trans_le c3.1
  have e := triple_rate ha hb hc
  have m1 : A.μ {a,b} ≤ M := A.rates.toCover.mono (by simp [insert_subset_iff])
  have m2 : A.μ {a,c} ≤ M := A.rates.toCover.mono (by simp [insert_subset_iff])
  have m3 : A.μ {b,c} ≤ M := A.rates.toCover.mono (by simp)
  have mp := l1.trans_le m1
  have eq : 19/1000 ≤ 2/3*tangentPrice := by
    rw [tangentPrice,←mul_assoc];exact double_discount.le
  change _ ≤ 3+M-max 0 (2-M) at e
  rcases le_total M 2 with l|l
  · have h := I_two.ge.trans (I_decreasing mp l)
    rw [max_eq_left h,θ_full h]
    rw [max_eq_right (sub_nonneg.mpr l)] at e
    linarith only [mul_le_mul_of_nonneg_left e tangent_pos,uniform_secant l1 m1 l,
      uniform_secant l2 m2 l,uniform_secant l3 m3 l,lower_price mp l,eq]
  · have h := (I_decreasing (by norm_num) l).trans I_two.le
    rw [max_eq_right h]
    rw [max_eq_left (sub_nonpos.mpr l)] at e
    have bnd : M ≤ 3 := triple_mu_le A.rates.toCover ha hb hc
    have q := theta_max l bnd
    linarith only [mul_le_mul_of_nonneg_left e tangent_pos,lower_price l1 c1.2,
      lower_price l2 c2.2,lower_price l3 c3.2,mul_le_mul_of_nonneg_left q tangent_pos,
      mul_le_mul_of_nonneg_right eq (θ_bounds M).1]
end
end DD.Late
