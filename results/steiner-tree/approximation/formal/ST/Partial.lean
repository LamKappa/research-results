import ST.RowPay
/-! An untouched core can keep the discount while other users disappear.
The protection cap is fixed at purchase, including for short chains. -/
namespace ST.Deal
open Local
variable {E : Type} {j : Lane} {d t m s : ℕ}

def reserve (j : Lane) (d t s : ℕ) : ℚ :=
  (↑(t-s:ℕ):ℚ) * j.charge d t + extra t s

theorem reserve_nonneg (le : s≤t) : 0 ≤ reserve j d t s :=
  add_nonneg (mul_nonneg (by positivity) (Lane.charge_nn ..)) (extra_nn le)

structure Better (d : ℕ) (v w : Book) (b : ℝ) : Prop where
  nn : 0 ≤ b
  p : v .p = w .p
  q : v .q = w .q
  l : v .l' ≤ w .l'
  r : v .r' ≤ w .r'
  g : g v ≤ g w
  gr : gr v ≤ gr w
  x : v .x' = w .x'
  u : v .u' = w .u'
  z : v .z ≤ w .z
  pay : w .z - v .z + w .tax - v .tax ≤ d*b

theorem Better.good {v w : Book} {b : ℝ} (i : Better d v w b) : Improves d v w b := by
  have a : alpha v = alpha w := by rw [alpha,alpha,i.p,i.q]
  have h := i.pay
  have l := i.l
  have t := i.z
  have u := i.g
  have p := i.r
  refine ⟨i.nn,by linarith,?_,?_,?_,?_,?_⟩
  · unfold slip;linarith [i.p,i.q]
  · unfold M;linarith [i.x]
  · unfold N;linarith [i.gr,i.u]
  · unfold N;linarith [i.u]
  unfold alt;linarith [i.u]

theorem one_better (hd : 3≤d) (h : j.Proper s m) (le : s≤t) :
    Better d (j.record d t m) (j.record d s m) (reserve j d t s : ℝ) := by
  have x (sl : 2 ≤ s) : (inv (t-1) : ℝ) ≤ (inv (s-1) : ℝ) := by
    exact_mod_cast inv_le (by omega : 1≤s-1) (by omega : s-1≤t-1)
  have y (sl : 2 ≤ s) : (inv (t-1):ℝ) - (inv t:ℝ) ≤ (inv (s-1):ℝ) - (inv s:ℝ) := by
    have v : (gap t:ℝ) ≤ (gap s:ℝ) := by exact_mod_cast gap_le sl le
    simpa only [gap,Rat.cast_sub] using v
  have k : (cap t:ℝ) ≤ (cap s:ℝ) := by exact_mod_cast cap_le le
  have m0 : 0 ≤ (reserve j d t s:ℝ) := by exact_mod_cast (reserve_nonneg (j:=j) (d:=d) le)
  have ok := h.1
  constructor
  · exact m0
  · cases j <;> rfl
  · cases j <;> rfl
  · cases j <;> first | exact le_rfl | exact x ((show 2≤3 by decide).trans ok)
  · cases j <;> first | exact le_rfl | exact x ok
  · cases j <;> first | exact le_rfl | exact y ((show 2≤3 by decide).trans ok)
  · cases j <;> first | exact le_rfl | exact y ok
  · cases j <;> rfl
  · cases j <;> rfl
  · cases j <;> first | exact le_rfl | exact k
  by_cases hr : j=Lane.r
  · subst j
    have z : ((cap s - cap t + tax d s - tax d t : ℚ) : ℝ) ≤
        ((d * reserve .r d t s : ℚ) : ℝ) := by
      exact_mod_cast batch_tax hd (show 2 ≤ s from ok) le
    push_cast at z
    exact z
  have e : 0 ≤ (d:ℝ)*(reserve j d t s:ℝ) := mul_nonneg (by positivity) m0
  cases j <;> first | contradiction | simpa [Lane.record,Lane.unit] using e

theorem Better.total {S : Finset E} {c b : E → ℝ} {v w : E → Book}
    (hc : ∀ e ∈ S, 0 ≤ c e) (h : ∀ e ∈ S, Better d (v e) (w e) (b e)) :
    Better d (many S c v) (many S c w) (∑ e ∈ S, b e * c e) := by
  constructor
  · exact Finset.sum_nonneg fun e he => mul_nonneg (h e he).nn (hc e he)
  · exact Finset.sum_congr rfl fun e he => congrArg (· * c e) (h e he).p
  · exact Finset.sum_congr rfl fun e he => congrArg (· * c e) (h e he).q
  · exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (h e he).l (hc e he)
  · exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (h e he).r (hc e he)
  · simp only [ST.Deal.g,many,←Finset.sum_sub_distrib,← sub_mul]
    exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (h e he).g (hc e he)
  · simp only [ST.Deal.gr,many,←Finset.sum_sub_distrib,← sub_mul]
    exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (h e he).gr (hc e he)
  · exact Finset.sum_congr rfl fun e he => congrArg (· * c e) (h e he).x
  · exact Finset.sum_congr rfl fun e he => congrArg (· * c e) (h e he).u
  · exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (h e he).z (hc e he)
  simp only [many,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib,
    ← sub_mul,← add_mul,← mul_assoc]
  exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (h e he).pay (hc e he)

theorem stay {S : Finset E} {c : E → ℝ} (hc : ∀ e ∈ S, 0 ≤ c e)
    (lane : E → Lane) (old new floor : E → ℕ)
    (hd : 3≤d)
    (good : ∀ e ∈ S, (lane e).Proper (new e) (floor e))
    (less : ∀ e ∈ S, new e ≤ old e) :
    f d (many S c (fun e => (lane e).record d (old e) (floor e))) -
    f d (many S c (fun e => (lane e).record d (new e) (floor e))) ≤
    ∑ e ∈ S, (reserve (lane e) d (old e) (new e) : ℝ)*c e := by
  have t := Better.total hc (fun e he => one_better hd (good e he) (less e he))
  exact t.good.loss (by omega)
end ST.Deal
