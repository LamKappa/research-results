import DD.Late.Reach
import DD.Late.Caps
namespace DD.Late
open KSum Finset Price Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] (A : World V ι)

def borrow (j k : ℕ) (v : V) (t : BTree V) (δ l : ℝ) :=
  toll A j k v (sites t (l+δ))
def rent (j k : ℕ) (v : V) (t : BTree V) (δ : ℝ) :=
  width (borrow A j k v t δ)
def bothRent (k : ℕ) (v : V) (t : BTree V) (δ : ℝ) :=
  rent A 0 k v t δ + if k=3 then rent A 1 k v t δ else 0
def cutInterest (k : ℕ) (v : V) (t : BTree V) (m l : ℝ) :=
   max 0 (interference A k v (sites t l)-Δ m/3)

variable {A} {v : V} {t : BTree V} {m δ' l H : ℝ} {k : ℕ}

theorem debt_sum (A : World V ι) (k) (v : V) (t : BTree V) (δ') :
    bothRent A k v t δ' =
    width (fun l => interference A k v (sites t (l+δ'))) := by
  simp only [paid_back,bothRent,rent]
  split <;> simp only [Lin.add,add_zero] <;> rfl

theorem no_cost (A : World V ι) (k) (v : V) :
    interference A k v ∅ = 0 := by
  rw [paid_back,toll_zero,toll_zero];split <;> simp

theorem toll_bound (A : World V ι) (k n : ℕ) (v : V) (t : BTree V) (δ')
    (h : v ∈ A.U) : Budget.Bound (borrow A n k v t δ') (space t - δ') s := by
  constructor
  · intro x _ lt
    rw [borrow,empty (show space t < x+δ' by linarith),toll_zero]
  · intro x _
    refine ⟨toll_pos h ..,?_⟩
    have q : pv n (covariance A k v (sites t (x+δ'))) ≤ pv n p :=
      pv_mono (c:=1) _ (fun _ z => (cov_cap _ (ptime z) h _).2)
        fun _ z => (sub_le_self _ (cov_cap _ (ptime z) h _).1).trans (p_le (ptime z))
    refine q.trans ?_
    rw [←late_plain,pv_eq]
    refine late_le (c:=1) (fun u hu => ?_)
    have up := p_le (ptime hu)
    have pos := (p_pos u).le
    have q0 := qpow n hu
    have lo := mul_nonneg (mul_nonneg pos q0.1) pos
    exact ⟨(mul_le_of_le_one_left pos ((mul_le_of_le_one_right pos q0.2).trans up)),
      by rw [one_mul];linarith⟩

theorem interest_simple (A : World V ι) (k v t m) : Simple (cutInterest A k v t m) :=
  (reach_simple t t.near).map (fun B => max 0 (interference A k v B-Δ m/3))

theorem interest_bound (sk : shape k) (h : A.Region t) (hv : v ∈ A.U) (m) :
    Budget.Bound (cutInterest A k v t m) (space t) both := by
  have nn := div_nonneg (Δ_pos m) (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨?_,fun x _ => ⟨le_max_left ..,max_le reserve_upper.2.2.1
    ((sub_le_self _ nn).trans (bound_interest sk hv (spots h x)))⟩⟩
  intro x _ e
  rw [cutInterest,empty e,no_cost,max_eq_left (by linarith)]

/-- An ancestor never needs more than the sender's physical height.
Subtract the per-height Δ debit before shifting, so that no unneeded
height of the child is charged to the parent. -/
theorem room (sk : shape k) (h : A.Region t) (hv : v ∈ A.U)
    (dh : 0 ≤ δ') (H0 : 0 ≤ H) (height : t.near ≤ H+δ') (m : ℝ) :
    bothRent A k v t δ' ≤ width (cutInterest A k v t m) + (Δ m/3)*H := by
  let f := cutInterest A k v t m
  have edge : ∀ x, t.near < x → f x = 0 :=
    fun x lt => (interest_bound sk h hv m).edge x
      (h.legal |> fun n => (t.near_nonneg n).trans_lt lt)
      (((space_bounds h.legal).2).trans_lt lt)
  have up := (interest_bound sk h hv m)
  have g : width (fun l => f (l+δ')) ≤ width f := by
    rw [(interest_simple A k v t m).finite_shift dh edge]
    exact sub_le_self _ (up.cut _).nn
  have p : 0 ≤ Δ m/3 := div_nonneg (Δ_pos _) (by norm_num)
  let F (l : ℝ) := interference A k v (sites t (l+δ'))
  have low : Budget.Bound F H both := by
    refine ⟨?_,fun x _ => ⟨(costs hv k _).1,bound_interest sk hv (spots h _)⟩⟩
    intro x _ e
    have z : space t < x+δ' := (space_bounds h.legal).2.trans_lt (by linarith)
    dsimp only [F];rw [empty z,no_cost]
  rw [debt_sum]
  have out := (up.drop dh).add ((Budget.Bound.bar H).scale p)
  have key : width F ≤ width (fun x => f (x+δ') + (Δ m/3)*upto H x) := by
    refine low.compare out ?_
    intro x hx
    by_cases a : x ≤ H
    · rw [upto,ite_eq_left a,mul_one]
      exact sub_le_iff_le_add.mp (le_max_right ..)
    · rw [low.edge _ hx (lt_of_not_ge a)]
      exact out.nonneg hx
  rw [Lin.add,Lin.mul,paid_upto H0] at key
  exact key.trans (add_le_add g le_rfl)
end
end DD.Late
