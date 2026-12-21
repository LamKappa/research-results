import Word3.OrbitAverage
import Mathlib.Data.Nat.Choose.Multinomial

/-!
A mode bound for iid draws conditioned to a prescribed histogram. We count
a histogram class by decorating each fibre with a permutation. This gives
a polynomial conditioning loss without an approximation to factorials.
-/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped Classical BigOperators Nat

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

def hist (f : G → I) (i : I) := Fintype.card {g // f g = i}

abbrev Assignments (G : Type*) [Fintype G] (n : I → ℕ) := {f : G → I // hist f = n}

omit [DecidableEq G] in
theorem hist_sum (f : G → I) : ∑ i, hist f i = Fintype.card G := by
  simpa only [hist,Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv f)

omit [DecidableEq G] in
theorem hist_prod {M : Type*} [CommMonoid M] (f : G → I) (u : I → M) :
    (∏ g, u (f g)) = ∏ i, (u i) ^ hist f i := by
  rw [← Fintype.prod_fiberwise' f u]
  simp only [hist,prod_const,card_univ]

omit [DecidableEq G] in
theorem hist_weight (f : G → I) (u : I → ℕ) :
    (∑ g, u (f g)) = ∑ i, hist f i * u i := by
  rw [← Fintype.sum_fiberwise' f u]
  simp only [hist,sum_const,card_univ,smul_eq_mul]

omit [Fintype I] [DecidableEq G] in
theorem hist_equiv {H : Type*} [Fintype H] (f : H → I) (e : G ≃ H) :
    hist (f ∘ e) = hist f := by
  funext i
  exact Fintype.card_congr (Equiv.subtypeEquiv e (fun g => Iff.rfl))

private def project (f : G → I) (p : Equiv.Perm G) : Assignments G (hist f) :=
  ⟨f ∘ p, hist_equiv _ _⟩

private def fibreEquiv (f : G → I) (v : Assignments G (hist f)) :
    {p : Equiv.Perm G // project f p = v} ≃
      (∀ i, {g // v.val g = i} ≃ {g // f g = i}) where
  toFun p i := p.val.subtypeEquiv (by
    intro g
    have hh := congrFun (congrArg Subtype.val p.property) g
    change f (p.val g) = v.val g at hh
    rw [hh])
  invFun e := ⟨Equiv.ofFiberEquiv e,Subtype.ext (funext (Equiv.ofFiberEquiv_map e))⟩
  left_inv p := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv e := by
    funext i
    apply Equiv.ext
    rintro ⟨g,hg⟩
    subst i
    rfl

private theorem fibre_card (f : G → I) (v : Assignments G (hist f)) :
    Fintype.card {p : Equiv.Perm G // project f p = v} = ∏ i, (hist f i)! := by
  rw [Fintype.card_congr (fibreEquiv f v), Fintype.card_pi]
  refine prod_congr rfl fun i _ => ?_
  have he : Fintype.card {g // v.val g = i} = Fintype.card {g // f g = i} :=
    congrFun v.property i
  rw [Fintype.card_equiv (Fintype.equivOfCardEq he), he]
  rfl

theorem histogram_count (f : G → I) :
    Fintype.card (Assignments G (hist f)) * (∏ i, (hist f i)!) = (Fintype.card G)! := by
  have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv (project f))
  rw [Fintype.card_sigma, Fintype.card_perm] at hc
  simpa only [fibre_card, sum_const,card_univ,smul_eq_mul] using hc

omit [DecidableEq G] in
theorem hist_exists (n : I → ℕ) (h : ∑ i, n i = Fintype.card G) : Nonempty (Assignments G n) := by
  let H := Σ i, Fin (n i)
  have hh : Fintype.card G = Fintype.card H := by simp [H,h]
  let e := Fintype.equivOfCardEq hh
  let f : H → I := fun z => z.1
  refine ⟨⟨f ∘ e, (hist_equiv f e).trans ?_⟩⟩
  funext i
  let g : Fin (n i) → {b : H // f b = i} := fun x => ⟨⟨i,x⟩,rfl⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b he
      have h' := congrArg Subtype.val he
      change (Sigma.mk i a : H) = Sigma.mk i b at h'
      exact eq_of_heq (Sigma.mk.inj h').2
    · rintro ⟨⟨j,x⟩,hj⟩
      change j = i at hj
      subst j
      exact ⟨x,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective g hg)).symm.trans (Fintype.card_fin _)

private theorem poisson_mode (n k : ℕ) : n ^ k * n ! ≤ n ^ n * k ! := by
  rcases le_total n k with h|h
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih =>
      rw [pow_succ,Nat.factorial_succ]
      calc
        _ = n * (n ^ k * n !) := by ring
        _ ≤ (k+1) * (n ^ n * k !) := Nat.mul_le_mul (by omega) ih
        _ = _ := by ring
  · have H (j : ℕ) (hj : k ≤ j) (hjn : j ≤ n) :
        n ^ k * j ! ≤ n ^ j * k ! := by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j h ih =>
        rw [pow_succ,Nat.factorial_succ]
        calc
          _ = (j+1) * (n ^ k * j !) := by ring
          _ ≤ n * (n ^ j * k !) := Nat.mul_le_mul hjn (ih (by omega))
          _ = _ := by ring
    exact H n h le_rfl


private theorem mode_le (n k : I → ℕ) (hn : Nonempty (Assignments G n)) :
    Fintype.card (Assignments G k) * (∏ i, n i ^ k i) ≤
    Fintype.card (Assignments G n) * (∏ i, n i ^ n i) := by
  by_cases hk : Nonempty (Assignments G k)
  · obtain ⟨f,hf⟩ := hn
    obtain ⟨g,hg⟩ := hk
    have hcf := histogram_count f
    have hcg := histogram_count g
    rw [hf] at hcf
    rw [hg] at hcg
    let m := ∏ i, (n i)!
    let r := ∏ i, (k i)!
    have hm : 0 < m := prod_pos fun _ _ => Nat.factorial_pos _
    have hr : 0 < r := prod_pos fun _ _ => Nat.factorial_pos _
    have hh := prod_le_prod (s:=univ) (fun i _ => poisson_mode (n i) (k i))
    rw [prod_mul_distrib,prod_mul_distrib] at hh
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hm hr)
    calc
      _ = (Fintype.card (Assignments G k) * r) * ((∏ i, n i ^ k i) * m) := by ring
      _ = (Fintype.card (Assignments G n) * m) * ((∏ i, n i ^ k i) * m) := by
        rw [show Fintype.card (Assignments G k) * r = Fintype.card (Assignments G n) * m
          from hcg.trans hcf.symm]
      _ ≤ (Fintype.card (Assignments G n) * m) * ((∏ i, n i ^ n i) * r) :=
        Nat.mul_le_mul_left _ hh
      _ = _ := by ring
  · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hk),zero_mul]
    exact Nat.zero_le _

/-- The probability of the prescribed histogram under the product law of
its own frequencies is at least (N+1)^(-card I). This natural-number form
has no division and also covers an empty sample. -/
theorem histogram_lower (n : I → ℕ) (h : ∑ i, n i = Fintype.card G) :
    Fintype.card G ^ Fintype.card G ≤ (Fintype.card G + 1) ^ Fintype.card I *
      (Fintype.card (Assignments G n) * ∏ i, n i ^ n i) := by
  let K := Fintype.piFinset (fun _ : I => range (Fintype.card G + 1))
  have hu (f : G → I) (_ : f ∈ univ) : hist f ∈ K := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_range.mpr (Nat.lt_succ_of_le (Fintype.card_subtype_le _))
  have he : Fintype.card G ^ Fintype.card G = ∑ f : G → I, ∏ g, n (f g) := by
    rw [← Fintype.prod_sum (fun (_:G) (i:I) => n i)]
    simp only [h,prod_const,card_univ]
  rw [he,← sum_fiberwise_of_maps_to hu]
  have hc : K.card = (Fintype.card G + 1) ^ Fintype.card I := by
    simp only [K,Fintype.card_piFinset,card_range,prod_const,card_univ]
  rw [← hc,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro k _
  refine le_trans ?_ (mode_le n k (hist_exists n h))
  rw [Fintype.card_subtype,← smul_eq_mul, ← sum_const]
  apply le_of_eq
  exact sum_congr rfl fun f hf => by rw [hist_prod,(mem_filter.mp hf).2]

/-- Upper bound a conditional product expectation by a pointwise tilted
product bound and the reciprocal of the conditioning probability. -/
theorem histogram_expect [Nonempty G] (n : I → ℕ) (h : ∑ i, n i = Fintype.card G)
    (hn : ∀ i, 0 < n i) (u : G → I → ℝ) (hu : ∀ g i, 0 ≤ u g i)
    (b : G → ℝ) (hb : ∀ g, ∑ i, (n i : ℝ)*u g i ≤ (Fintype.card G:ℝ)*b g) :
    (𝔼 v : Assignments G n, ∏ g, u g (v.val g)) ≤
      ((Fintype.card G:ℝ) + 1) ^ Fintype.card I * (∏ g, b g) := by
  let m : ℝ := Fintype.card G
  let c : ℝ := Fintype.card (Assignments G n)
  let k : ℝ := (m+1)^Fintype.card I
  let q : ℝ := ∏ i, (n i : ℝ) ^ n i
  have hc : 0 < c := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (hist_exists n h))
  have hq : 0 < q := prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (hn i)) _
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hf : m ^ Fintype.card G ≤ k * (c*q) := by
    dsimp [m,k,c,q]
    exact_mod_cast histogram_lower n h
  have hbt (g : G) : 0 ≤ b g := by
    have hx : 0 ≤ m*b g := (sum_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg (n i)) (hu g i)).trans (hb g)
    exact nonneg_of_mul_nonneg_right hx hm
  let w (f : G → I) := ∏ g, (n (f g):ℝ)*u g (f g)
  have hh : q * (∑ v : Assignments G n, ∏ g, u g (v.val g)) ≤ ∑ f : G → I, w f := by
    rw [mul_sum]
    calc
      _ = ∑ v : Assignments G n, w v.1 := by
        apply sum_congr rfl
        intro v _
        unfold w
        rw [prod_mul_distrib,hist_prod v.val (fun i => (n i : ℝ)),v.property]
      _ = ∑ f : G → I with hist f = n, w f := by
        symm
        exact sum_subtype _ (fun _ => by simp) _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun f _ _ => prod_nonneg fun g _ => mul_nonneg (Nat.cast_nonneg _) (hu _ _))
  have hl : (∑ f : G → I, w f) ≤ m ^ Fintype.card G * ∏ g, b g := by
    unfold w
    rw [← Fintype.prod_sum (fun g i => (n i : ℝ)*u g i),
      ← card_univ,← prod_const,← prod_mul_distrib]
    exact prod_le_prod₀ (fun g _ => sum_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (hu g i)) fun g _ => hb g
  rw [Fintype.expect_eq_sum_div_card]
  apply (div_le_iff₀ hc).mpr
  apply (mul_le_mul_iff_right₀ hq).mp
  exact (hh.trans hl).trans ((mul_le_mul_of_nonneg_right hf
    (prod_nonneg fun g _ => hbt g)).trans_eq (by change k*(c*q)*_ = q*(k*_ * c); ring))

end Word3.Orbit
