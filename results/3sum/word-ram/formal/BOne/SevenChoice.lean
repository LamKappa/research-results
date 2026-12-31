import BOne.SevenAverage

/-! Adaptation of the averaging argument from W1 OrbitDesign to the
seven-position action. No discount from assuming a free action. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace BOne.Seven
open Finset Word3.Orbit
open scoped BigOperators Classical

instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem exception {A : Type} [Fintype A] [Nonempty A] (x : A)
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

variable {I X T : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype T] [DecidableEq T] [AddCommGroup T] {k : ℕ}

abbrev Seeds (I X T : Type) [Fintype I] (k : ℕ) :=
  (X → I → S) × (T → Draw I k)
abbrev Tail (X : Type) := X → S

def score (D : Seeds I X T k) (p : Bool) :=
  𝔼 t : T, 𝔼 u : T, 𝔼 x : Tail X, base p ^ crossings (D.2 t) (D.2 u) (matrix D.1 x)

def price (I X T : Type) [Fintype I] [Fintype X] [DecidableEq X] [Fintype T] (p : Bool) (k : ℕ) :=
  (1 / (Fintype.card (Tail X):ℝ) + budget true p k) / Fintype.card T +
    ((Fintype.card I:ℝ)+1)^56 * budget false p k

omit [DecidableEq T] [AddCommGroup T] [DecidableEq I] in
theorem nn (D : Seeds I X T k) (p : Bool) : 0 ≤ score D p :=
  avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => pow_nonneg (base_pos p).le _

omit [DecidableEq T] [AddCommGroup T] [DecidableEq I] in
theorem price_pos (p : Bool) (k : ℕ) : 0 < price I X T p k := by
  have ht := budget_pos true p k
  have hd := budget_pos false p k
  unfold price;positivity

theorem score_avg [Nonempty I] (hk : 0 < k) (hN : Fintype.card I = width*k)
    (p : Bool) : (𝔼 D : Seeds I X T k, score D p) ≤ price I X T p k := by
  let _ : Nonempty (Draw I k) := hist_exists (counts k) ((count_sum k).trans hN.symm)
  unfold score price
  rw [expect_comm]
  apply avg_bound
  intro t
  rw [expect_comm]
  apply exception t _ _ _ (mul_nonneg (by positivity) (budget_pos ..).le)
  · rw [avg_pair,expect_comm]
    apply avg_bound
    intro L
    rw [expect_comm]
    apply exception 0 _ _ _ (budget_pos ..).le
    · simp [crossings,cross_zero]
    · intro y hy
      change (𝔼 R : X → I → S, base p ^ crossings (L t) (L t) (matrix R y)) ≤ _
      rw [matrix_average y hy (fun r : I → S => base p ^ crossings (L t) (L t) r)]
      exact same_bound (L t) p
  · intro u hu
    rw [avg_pair]
    apply avg_bound
    intro R
    rw [expect_comm]
    apply avg_bound
    intro y
    change (𝔼 L : T → Draw I k, base p ^ crossings (L t) (L u) (matrix R y)) ≤ _
    rw [avg_two hu (fun s v : Draw I k => base p ^ crossings s v (matrix R y))]
    exact avg_bound fun a => changed_bound hk hN a _ p

theorem choice [Nonempty I] (hk : 0 < k) (hN : Fintype.card I = width*k) :
    ∃ D : Seeds I X T k, ∀ p, score D p ≤ 2 * price I X T p k := by
  let _ : Nonempty (Draw I k) := hist_exists (counts k) ((count_sum k).trans hN.symm)
  have ha := price_pos (I:=I) (X:=X) (T:=T) false k
  have hb := price_pos (I:=I) (X:=X) (T:=T) true k
  let f := fun D : Seeds I X T k =>
    score D false / price I X T false k + score D true / price I X T true k
  have he : (𝔼 D, f D) ≤ 2 := by
    unfold f
    rw [expect_add_distrib,←expect_div,←expect_div]
    have e := (div_le_one ha).mpr (score_avg hk hN false)
    have u := (div_le_one hb).mpr (score_avg hk hN true)
    linarith only [e,u]
  obtain ⟨D,_,hD⟩ := exists_le_of_expect_le univ_nonempty he
  unfold f at hD
  refine ⟨D,?_⟩
  intro p
  cases p
  · exact (div_le_iff₀ ha).mp ((le_add_of_nonneg_right (div_nonneg (nn D true) hb.le)).trans hD)
  · exact (div_le_iff₀ hb).mp ((le_add_of_nonneg_left (div_nonneg (nn D false) ha.le)).trans hD)

end BOne.Seven
