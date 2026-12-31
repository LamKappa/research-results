import RP.SF165.Stop.CutMenu

/-! Prefix survival and true-price cuts. All choices depend only on
the actual prefix. Even a suppressed tail is charged in full if still
untouched at the end. Only the two-point survival lower bound is used. -/

namespace R65.Stop
noncomputable section
open Finset Clock
open scoped Classical

namespace Offer

variable {V X : Type} {A : Flow V X} {r : Offer V X} {Good : Offer V X → Prop}
    {i : V} {B : Finset V} {p l : V → ℚ} {D : ℚ}

theorem survival {x : X} (hi : i ∈ A.fresh x) (hs : B ⊆ A.fresh x)
    (f : V → ℚ) (C : ℚ) (t m : ℕ) :
    z m*C + (z m)^2 * (∑ v ∈ B, f v) ≤
    (A.run t m x).eval (fun y =>
      C * mark (i ∈ A.fresh y) +
      ∑ v ∈ B, max 0 (f v) * mark (i ∈ A.fresh y ∧ v ∈ A.fresh y)) := by
  rw [Mean.add,Mean.mul,A.alive_at hi,mul_comm (z m) C,Mean.sum,mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro v hv
  rw [Mean.mul,mul_comm _ (f _)]
  exact mul_le_mul (le_max_right _ _) (A.pair_at hi (hs hv) t m)
    (sq_nonneg _) (le_max_left _ _)

theorem Splice.at_prefix (a : Splice Good r i B p l D)
    (hn : ∀ y, 0 ≤ r.gain y) {n : ℕ} (ih : ∀ q, Good q → q.Bound A n)
    (t : ℕ) (y : X) :
    z n * ((r.amount - (∑ v ∈ B, (p v - l v))) * mark (i ∈ A.fresh y) +
      ∑ v ∈ B, max 0 (benefit n p l v) * mark (i ∈ A.fresh y ∧ v ∈ A.fresh y)) ≤
        (A.run t n y).eval r.gain := by
  by_cases hi : i ∈ A.fresh y
  · simp only [mark_and,mark_yes hi,mul_one,one_mul]
    exact a.step ih hi
  simp only [mark_and,mark_no hi,mul_zero,zero_mul,sum_const_zero,add_zero]
  exact (A.run t n y).lower hn

theorem Splice.bound (a : Splice Good r i B p l D)
    (hn : ∀ y, 0 ≤ r.gain y) {n : ℕ} (ih : ∀ q, Good q → q.Bound A n)
    (t m : ℕ) (x : X) (hx : r.live ⊆ A.fresh x) :
    z (m+n)*(r.amount - qz m*(r.tail-D) - z m*U n*r.tail) ≤
      (A.run t (m+n) x).eval r.gain := by
  rw [A.split]
  refine le_trans ?_ ((A.run t m x).mono (a.at_prefix hn ih (t+m)))
  rw [Mean.mul,z_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (survival (hx a.second) (a.tails.trans hx) (benefit n p l) _ t m) (z_pos _).le)
  unfold benefit
  rw [sum_sub_distrib (s:=B) (f:=fun v => p v - l v),← mul_sum,sum_sub_distrib,a.total]
  have hl : z m*z n*qz m*D ≤ z m*z n*qz m*(∑ v ∈ B, l v) :=
    mul_le_mul_of_nonneg_left a.credit
      (mul_nonneg (mul_pos (z_pos _) (z_pos _)).le (qz_nn _))
  unfold qz at *
  linarith only [hl]

/-- One stable tree supplies two simultaneous inequalities on the same
set of marks. Its recursively recut pieces can have their own second points. -/
structure Stable (A : Flow V X) (Good : Offer V X → Prop) : Prop where
  nonneg : ∀ q, Good q → ∀ y, 0 ≤ q.gain y
  cases : ∀ q, Good q → (q.amount ≤ 0 ∧ 0 ≤ q.tail) ∨
    ∃ i B p l D, Direct A q D ∧ Splice Good q i B p l D

theorem Stable.bound (h : Stable A Good) (n : ℕ) :
    ∀ r, Good r → r.Bound A n := by
  induction n with
  | zero =>
    intro r hr t x hx
    rcases h.cases r hr with h₀|⟨_,_,_,_,_,hd,_⟩
    · rw [U_zero,zero_mul,sub_zero,z_start,one_mul]
      exact h₀.1.trans ((A.run t 0 x).lower (h.nonneg _ hr))
    have hh := hd.bound 0 t x hx
    rw [qz,z_start,sub_self,zero_mul,sub_zero] at hh
    rwa [U_zero,zero_mul,sub_zero,z_start]
  | succ n ih =>
    intro r hr t x hx
    rcases h.cases r hr with h₀|⟨_,_,_,_,_,hd,hs⟩
    · exact (mul_nonpos_of_nonneg_of_nonpos (z_pos _).le
        (sub_nonpos.mpr (h₀.1.trans (mul_nonneg (U_nn _) h₀.2)))).trans
        ((A.run t _ x).lower (h.nonneg _ hr))
    apply blend (hd.bound _ t x hx)
    have hh := hs.bound (h.nonneg _ hr) ih t 1 x hx
    rw [Nat.one_add,show qz 1=Cfg.h by rw [qz,z,pow_one]; ring,
      show z 1=1-Cfg.h by rw [z,pow_one]] at hh
    exact hh

end Offer

end
end R65.Stop
