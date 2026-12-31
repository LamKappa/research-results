import DD.Late.Rates
import DD.Late.Assign
/-! The two saturation rules in §6.1. With three retained contacts the
sender pays both covariance debits. With four, it pays only the first
one. Each case has exactly the same absolute mass ceiling. -/
namespace DD.Late
open Budget Clock Price Finset
noncomputable section

def omega (k : ℕ) (t : ℝ) := if k = 3 then p t+p t*q t else p t
def shape (k : ℕ) := k = 3 ∨ k = 4
theorem omega_range (k : ℕ) {t : ℝ} (h : dusk t) :
    0 ≤ omega k t ∧ omega k t ≤ 1/3 := by
  have l := late_p h.le
  have p0 := (p_pos t).le
  have m : p t+p t*q t ≤ 1/3 := by
    have x := mul_nonneg (sub_nonneg.mpr l)
      (show 0 ≤ 2-s-p t by linarith [s_bounds.2])
    have y := reserve_lower.2.2
    unfold Price.h at y
    rw [q];linarith
  unfold omega
  split
  · exact ⟨add_nonneg p0 (mul_nonneg p0 (q_pos (ptime h))),m⟩
  · exact ⟨p0,by linarith [mul_nonneg p0 (q_pos (ptime h))]⟩

theorem ceiling_id {k} (sk : shape k) (t) :
    p t * reachCap k t + omega k t * (p t*(1-reachCap k t)) =
      p t - density 0 5 t := by
  rcases sk with rfl|rfl <;> norm_num [omega,reachCap,density,q] <;> ring

variable {V ι : Type} [DecidableEq V]
def interference (A : World V ι) (k) (i : V) (B : Finset V) :=
  late (fun t => omega k t * covariance A k i B t)
def totalCost (A : World V ι) (k) (i : V) (B : Finset V) :=
  late (covariance A k i B)

theorem paid_back (A : World V ι) (k) (i : V) (B : Finset V) :
    interference A k i B =
    toll A 0 k i B + if k=3 then toll A 1 k i B else 0 := by
  rw [interference,toll,pv0]
  by_cases e : k=3
  · rw [ite_eq_left e,toll,pv_eq]
    simp only [omega,e,ite_true,pow_one,add_mul,Lin.add]
  · simp only [omega,e,ite_false,add_zero]

variable {A : World V ι} {k : ℕ} {B : Finset V} {i : V}

theorem total_bounds (a : i ∈ A.U) (k : ℕ) (B : Finset V) :
    0 ≤ totalCost A k i B ∧ totalCost A k i B ≤ s := by
  refine ⟨late_positive (c:=1) fun _ h => ?_,?_⟩
  · rw [one_mul];exact cov_cap B (ptime h) a k
  · rw [←late_plain]
    refine late_le (c:=1) fun t h => ?_
    have z := cov_cap B (ptime h) a k
    exact ⟨z.2,by rw [one_mul];linarith [z.1]⟩

theorem costs (a : i ∈ A.U) (k : ℕ) (B : Finset V) :
    0 ≤ interference A k i B ∧ interference A k i B ≤ totalCost A k i B/3 := by
  have z : 0 ≤ interference A k i B := by
    rw [paid_back]
    exact add_nonneg (toll_pos a ..) (by split;exact toll_pos a ..;exact le_rfl)
  refine ⟨z,?_⟩
  rw [div_eq_inv_mul,totalCost,←Lin.mul]
  refine late_le (c:=1) (f:=fun t => omega k t * covariance A k i B t) ?_
  intro t h
  obtain ⟨v,p⟩ := cov_cap B (ptime h) a k
  obtain ⟨r,l⟩ := omega_range k h
  rw [one_mul]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) v,by linarith [mul_nonneg r v]⟩

theorem budget_ceiling (sk : shape k) (a : i ∈ A.U) (B : Finset V) :
    outlook A 0 k B + interference A k i B ≤ reserve := by
  rw [outlook,pv0,interference,←Lin.add]
  have m : reserve = late (fun t => p t-density 0 5 t) := by
    rw [Lin.sub,late_plain,nt5];ring
  rw [m]
  refine late_le (c:=1) ?_
  intro t h
  have n := ptime h
  obtain ⟨c0,cap⟩ := cap_profile A k B n
  obtain ⟨t0,t1⟩ := cov_bounds k B a n
  obtain ⟨o0,o1⟩ := omega_range k h
  have pos := (p_pos t).le
  have v := mul_le_mul_of_nonneg_left t1 o0
  have w := mul_nonneg (mul_nonneg pos (show 0 ≤ 1-omega k t by linarith))
    (sub_nonneg.mpr cap)
  have d0 : 0 ≤ density 0 5 t := mul_nonneg (pow_nonneg pos _) (qpow _ h).1
  exact ⟨by linarith only [v,w,ceiling_id sk t],
    by linarith [mul_nonneg pos c0,mul_nonneg o0 t0]⟩

theorem cov_upto (a : i ∈ A.U) (hk : 1 ≤ k) (bs : B ⊆ A.U) {t} (h : dusk t) :
    covariance A k i B t ≤ p t*q t := by
  rcases B.eq_empty_or_nonempty with rfl|ne
  · have z : (fun S => missed i S * eligible A k ∅ t S) = 0 := by
      funext S; simp [eligible,live,clear]
    rw [covariance,z,map_zero,no_cap _ _ (ptime h),mul_zero,sub_zero]
    exact mul_nonneg (p_pos _).le (q_pos (ptime h))
  · exact (cov_bounds k B a (ptime h)).2.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (le_min (cap_low hk (ptime h)) (nonempty_hit (ptime h) bs ne)) _)
      (p_pos _).le)

theorem bound_interest (sk : shape k) (a : i ∈ A.U) (bs : B ⊆ A.U) :
    interference A k i B ≤ both := by
  have good : 1 ≤ k := by rcases sk with rfl|rfl <;> decide
  have m : both = late (fun t => density 1 1 t + density 1 2 t) := by
    rw [Lin.add,nt1,nt2]
    norm_num [both,s,e,e₃,δ,δ₃]
  rw [m,interference]
  refine late_le (c:=2) ?_
  intro t h
  have n := ptime h
  have wp := (omega_range k h).1
  have lo := (p_pos t).le
  have q0 := q_pos n
  have z := mul_nonneg wp (cov_cap B n a k).1
  have p2 : p t ^ (1+1) ≤ p t := by rw [pow_succ,pow_one];exact mul_le_of_le_one_left lo (p_le n)
  have u (j : ℕ) : density 1 j t ≤ p t :=
    (mul_le_of_le_one_right (pow_nonneg lo _) (qpow j h).2).trans p2
  refine ⟨(mul_le_mul_of_nonneg_left (cov_upto a good bs h) wp).trans ?_,
    by linarith [u 1,u 2]⟩
  unfold density omega
  split
  · exact le_of_eq (by ring)
  · have e := mul_nonneg (sq_nonneg (p t)) (sq_nonneg (q t))
    norm_num;linarith

end
end DD.Late
