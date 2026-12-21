import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Uniform finite averages used throughout the four-position encoding. -/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped Classical BigOperators

variable {A B G : Type*} [Fintype A] [Fintype B] [Fintype G]

def flag (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem flag_yes {p : Prop} (h : p) : flag p = 1 := by simp [flag,h]
@[simp] theorem flag_no {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag,h]

theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num

theorem flag_mul (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases hp : p <;> simp [flag,hp]

theorem flag_or (p q : Prop) : flag (p ∨ q) ≤ flag p + flag q := by
  by_cases hp : p <;> by_cases hq : q <;> norm_num [flag,hp,hq]

theorem flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · simp [hp,h hp]
  · simpa [hp] using flag_nonneg q

theorem flag_not (p : Prop) : flag (¬p) = 1 - flag p := by
  by_cases hp : p <;> simp [flag,hp]

theorem sum_flag (p : A → Prop) [DecidablePred p] :
    ∑ a, flag (p a) = ((univ.filter p).card : ℝ) := by
  rw [← Finset.sum_boole (R:=ℝ)]
  exact sum_congr rfl fun a _ => by by_cases hp : p a <;> simp [hp]

theorem avg_flag (p : A → Prop) [DecidablePred p] :
    𝔼 a, flag (p a) = ((univ.filter p).card : ℝ) / Fintype.card A := by
  rw [Fintype.expect_eq_sum_div_card,sum_flag]

theorem avg_eq (x : A) : (𝔼 a, flag (a = x)) = 1 / Fintype.card A := by
  rw [avg_flag, show (univ.filter (fun a => a = x)) = {x} by ext; simp]
  simp

theorem avg_pair (f : A × B → ℝ) : (𝔼 v, f v) = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa only [univ_product_univ] using expect_product univ univ f

theorem avg_prod {I : Type*} [Fintype I] [DecidableEq I] {κ : I → Type*}
    [∀ i, Fintype (κ i)] (f : ∀ i, κ i → ℝ) :
    (𝔼 v : (∀ i, κ i), ∏ i, f i (v i)) = ∏ i, 𝔼 a, f i a := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_pi,Nat.cast_prod,
    prod_div_distrib, Fintype.prod_sum f]

theorem avg_congr {f g : A → ℝ} (h : ∀ a, f a = g a) :
    (𝔼 a, f a) = 𝔼 a, g a := expect_congr rfl fun a _ => h a

theorem avg_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    (𝔼 a, f a) ≤ 𝔼 a, g a := expect_le_expect fun a _ => h a

theorem avg_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ 𝔼 a, f a := expect_nonneg fun a _ => h a

theorem avg_bound [Nonempty A] {f : A → ℝ} {r : ℝ} (h : ∀ a, f a ≤ r) :
    (𝔼 a, f a) ≤ r := expect_le univ_nonempty fun a _ => h a

theorem avg_surj {U V : Type*} [Fintype U] [Fintype V] [AddGroup U] [AddGroup V]
    (L : U →+ V) (hs : Function.Surjective L) (f : V → ℝ) :
    (𝔼 u, f (L u)) = 𝔼 v, f v := by
  have h (v : V) : (𝔼 u, f (L u)) = 𝔼 u, f (L u + v) := by
    obtain ⟨w,rfl⟩ := hs v
    symm
    exact Fintype.expect_equiv (Equiv.addRight w) _ (fun u => f (L u)) fun u => by
      simp only [Equiv.coe_addRight,map_add]
  rw [← Fintype.expect_const (ι:=V) (𝔼 u, f (L u)), avg_congr h, expect_comm]
  have h' (u : U) : (𝔼 v, f (L u + v)) = 𝔼 v, f v :=
    Fintype.expect_equiv (Equiv.addLeft (L u)) _ f fun _ => rfl
  rw [avg_congr h',Fintype.expect_const]

variable [DecidableEq G]

/-- Exchange a random coordinate with a fresh independent variable. -/
theorem avg_refresh (g : G) (f : (G → A) → ℝ) [Nonempty A] :
    (𝔼 v, f v) = 𝔼 v, 𝔼 a, f (Function.update v g a) := by
  let ψ : (G → A) × A → (G → A) × A :=
    fun p => (Function.update p.1 g p.2, p.1 g)
  have hinv : Function.Involutive ψ := by
    rintro ⟨v,a⟩
    simp [ψ]
  let e : (G → A) × A ≃ (G → A) × A := ⟨ψ,ψ,hinv,hinv⟩
  have hh := Fintype.expect_equiv e (fun p => f (Function.update p.1 g p.2))
    (fun p => f p.1) (fun _ => rfl)
  rw [avg_pair,avg_pair] at hh
  simpa only [Fintype.expect_const] using hh.symm

theorem avg_eval [Nonempty A] (g : G) (f : A → ℝ) :
    (𝔼 v : G → A, f (v g)) = 𝔼 a, f a := by
  rw [avg_refresh g]
  simp only [Function.update_self, Fintype.expect_const]

theorem avg_two [Nonempty A] {g i : G} (h : i ≠ g) (f : A → A → ℝ) :
    (𝔼 v : G → A, f (v g) (v i)) = 𝔼 a, 𝔼 b, f a b := by
  rw [avg_refresh g]
  simp only [Function.update_self,Function.update_of_ne h]
  rw [expect_comm]
  exact avg_congr fun a => avg_eval i (f a)

theorem variance_sum [Nonempty A] (f : G → A → ℝ)
    (hm : ∀ i, (𝔼 a, f i a) = 0) :
    (𝔼 v : G → A, (∑ i, f i (v i)) ^ 2) = ∑ i, 𝔼 a, (f i a) ^ 2 := by
  simp only [pow_two, sum_mul_sum]
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro i _
  rw [expect_sum_comm,sum_eq_single i]
  · exact avg_eval i (fun a => f i a * f i a)
  · intro j _ h
    rw [avg_two h (fun a b => f i a * f j b)]
    simp only [← mul_expect,hm,mul_zero,expect_const_zero]
  · simp

end Word3.Orbit
