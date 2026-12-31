import DD.Budget.Exchange
/-! Both constants in (18) are obtained from the same pair and cutoff. -/
namespace DD.Budget
open Price Clock
noncomputable section

def refund (σ : ℝ) := late (fun t => p t*coin σ t)
def bonus (σ : ℝ) (i : ℕ) := early (fun t => (p t)^i*(q t)^2*coin σ t)

@[fun_prop] theorem cont_coin (σ : ℝ) : Continuous (coin σ) := by unfold coin;fun_prop

theorem pair_transfers {σ : ℝ} (lo : 0 ≤ σ) (hi : σ ≤ 1) :
    0 ≤ refund σ ∧ 3*refund σ ≤ bonus σ 1 ∧ 87/10*refund σ ≤ bonus σ 0 := by
  let R := ratio σ Price.cut
  have rp : 0 ≤ R := ratio_nn lo cut_pos
  have q1 (t : ℝ) : q t ≤ 1 := sub_le_self _ (p_pos _).le
  have a {t : ℝ} (ht : dusk t) : 0 < t := cut_pos.trans ht
  have b {t} (ht : dusk t) : 0 ≤ p t*coin σ t :=
    mul_nonneg (p_pos t).le (coin_high lo hi (a ht).le).1
  have c {t : ℝ} (ht : dusk t) : p t*coin σ t ≤ R*density 1 1 t := by
    rw [density,pow_one]
    exact (mul_le_mul_of_nonneg_left (coin_late lo hi ht) (p_pos _).le).trans_eq (by dsimp [R];ring)
  have up {t : ℝ} (ht : dusk t) : R*density 1 1 t ≤ R*p t := by
    refine mul_le_mul_of_nonneg_left ?_ rp
    unfold density
    rw [pow_one]
    exact (mul_le_of_le_one_right (sq_nonneg _) (q1 _)).trans
      (by rw [pow_two];exact mul_le_of_le_one_right (p_pos _).le (p_le (a ht).le))
  have k : refund σ ≤ R*e := by
    rw [←nt1,←Lin.mul]
    exact late_le (c:=R) fun t ht => ⟨c ht,
      (sub_le_self _ (b ht)).trans (up ht)⟩
  have m (i : ℕ) : R*early (density i 3) ≤ bonus σ i := by
    rw [bonus,←Lin.mul]
    refine Budget.compare (by fun_prop) (by fun_prop) ?_
    intro t ht
    have w := mul_le_mul_of_nonneg_left (coin_early lo hi ht)
      (mul_nonneg (pow_nonneg (p_pos t).le i) (sq_nonneg (q t)))
    refine le_trans (le_of_eq ?_) w
    dsimp [density,R];rw [pow_succ];ring
  refine ⟨late_positive (c:=R) fun t ht => ⟨b ht,(c ht).trans (up ht)⟩,?_,?_⟩
  · have h := m 1
    rw [bill1] at h
    linarith [mul_le_mul_of_nonneg_left extra_lower.1.le rp]
  · have h := m 0
    rw [book3] at h
    linarith [mul_le_mul_of_nonneg_left extra_lower.2.1.le rp]

variable {V ι : Type} [DecidableEq V]
namespace World
def paidPair (A : World V ι) (a b : V) := bonus (A.σ {a,b})
def hold (A : World V ι) (a b : V) := refund (A.σ {a,b})
def co (A : World V ι) (a b : V) := coin (A.σ {a,b})

theorem co_eq {A : World V ι} {a b : V} (x : a ∈ A.U) (y : b ∈ A.U) (t : ℝ) :
    A.co a b t = excess A.J A.G A.x t a b := by
  rw [excess,mu_pair A.rates.toCover x y];rfl

theorem pay_pair {A : World V ι} {a b : V} (x : a ∈ A.U) (y : b ∈ A.U) :
    0 ≤ A.hold a b ∧ 3*A.hold a b ≤ A.paidPair a b 1 ∧
      87/10*A.hold a b ≤ A.paidPair a b 0 := by
  obtain ⟨nn,hi⟩ := pair_bounds A.rates.toCover x y
  exact pair_transfers nn hi

end World
end
end DD.Budget
