import RP.SF165.Stop.Splice

/-! The three time slices of the stopping estimate. Prices are measured
net of the old groups at their full original peaks. In the last slice the
oldest mark on the most valuable point switches the comparison to singles. -/

namespace R65.Stop
noncomputable section
open Finset Clock
open scoped Classical

namespace Flow

variable {V X : Type} (A : Flow V X) {s : Finset V} {x : X}
  {p d : V → ℚ} {v i j : V} {u : ℚ}

def early (s : Finset V) (d : V → ℚ) (C : ℚ) (y : X) :=
  C - ∑ i ∈ s, d i * (1-mark (i ∈ A.fresh y))

theorem early_quote (hs : s ⊆ A.fresh x) (d : V → ℚ) (C : ℚ) (t n : ℕ) :
    (A.run t n x).eval (A.early s d C) =
      z n*C + qz n*(C - ∑ i ∈ s, d i) := by
  unfold early
  rw [Mean.sub,Mean.const,Mean.sum]
  have he (i : V) (hi : i ∈ s) :
      (A.run t n x).eval (fun y => d i*(1-mark (i ∈ A.fresh y))) = d i*qz n := by
    rw [Mean.mul,Mean.sub,Mean.const,A.alive_at (hs hi)]
    rfl
  rw [sum_congr rfl he,← sum_mul,qz]
  ring

def cross (i v : V) (p d : ℚ) (y : X) :=
  p * mark (i ∈ A.fresh y ∧ v ∉ A.fresh y) -
    d * mark (v ∈ A.fresh y ∧ i ∉ A.fresh y)

theorem mixed {v i : V} (hv : v ∈ A.fresh x) (t n : ℕ) :
    (A.run t n x).eval (fun y => mark (v ∈ A.fresh y ∧ i ∉ A.fresh y)) =
    z n - (A.run t n x).eval (fun y => mark (v ∈ A.fresh y ∧ i ∈ A.fresh y)) := by
  rw [← A.alive_at hv t n,← Mean.sub]
  exact Mean.congr _ fun y => by rw [mark_and,mark_and,mark_not]; ring

theorem cross_quote (hv : v ∈ A.fresh x) (hi : i ∈ A.fresh x)
    {a b : ℚ} (hle : b ≤ a) (t n : ℕ) :
    (A.run t n x).eval (A.cross i v a b) ≤ qz n*z n*(a-b) := by
  unfold cross
  rw [Mean.sub,Mean.mul,Mean.mul,A.mixed hi,A.mixed hv]
  have he (y : X) :
      mark (i ∈ A.fresh y ∧ v ∈ A.fresh y) = mark (v ∈ A.fresh y ∧ i ∈ A.fresh y) :=
    congrArg mark (propext and_comm)
  rw [Mean.congr _ he,← sub_mul,mul_comm (a-b)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hle)
  rw [qz]
  linarith only [A.pair_at hv hi t n]

/-- One original component. Input C already includes the original peak.
X and H₂ are the first and second ordered decreases. The second
prize is actually paid when j is fresh. Its change cancels only after
averaging the two equal marginals. -/
def late (v j : V) (s : Finset V) (p d : V → ℚ) (C b a σ : ℚ) (y : X) :=
  C * mark (v ∈ A.fresh y) + (∑ i ∈ s, A.cross i v (p i) (d i) y) -
    σ * (b * mark (v ∈ A.fresh y) + a * mark (v ∈ A.fresh y ∧ j ∈ A.fresh y)) +
    p j * (mark (j ∈ A.fresh y) - mark (v ∈ A.fresh y))

theorem late_quote (hv : v ∈ A.fresh x) (hj : j ∈ A.fresh x)
    (hs : s ⊆ A.fresh x) (hd : ∀ i ∈ s, d i ≤ p i)
    (C b : ℚ) {a σ : ℚ} (ha : 0 ≤ a) (hσ : 0 ≤ σ) (t n : ℕ) :
    (A.run t n x).eval (A.late v j s p d C b a σ) ≤
      z n*C + qz n*z n*((∑ i ∈ s, p i) - (∑ i ∈ s, d i)) -
      σ * (z n*b + (z n)^2*a) := by
  have he : (A.run t n x).eval (fun y => p j * (mark (j ∈ A.fresh y) - mark (v ∈ A.fresh y))) = 0 := by
    rw [Mean.mul,Mean.sub,A.alive_at hj,A.alive_at hv,sub_self,mul_zero]
  unfold late
  rw [Mean.add,he,add_zero,Mean.sub,Mean.add,Mean.sum,Mean.mul,Mean.mul,Mean.add,Mean.mul,Mean.mul,
    A.alive_at hv,mul_comm C,mul_comm b,← sum_sub_distrib,mul_sum]
  exact sub_le_sub (add_le_add le_rfl (sum_le_sum fun _ hi =>
      A.cross_quote hv (hs hi) (hd _ hi) t n))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right (A.pair_at hv hj t n) ha).trans_eq (mul_comm ..))) hσ)

end Flow

namespace Offer
variable {V X : Type} {A : Flow V X} {r : Offer V X} {Good : Offer V X → Prop}
    {i : V} {B : Finset V} {p l : V → ℚ} {D : ℚ}

theorem middle_quote (h : Stable A Good)
    (a : Splice Good r i B p l D) (hn : ∀ y, 0 ≤ r.gain y)
    (t j n : ℕ) (hj : n ≤ j) {x : X} (hx : r.live ⊆ A.fresh x) :
    z j * (r.amount - (1-z j / z n)*(r.tail-D) - (z j / z n)*U n*r.tail) ≤
      (A.run t j x).eval r.gain := by
  have e : z j / z n = z (j-n) := by
    rw [div_eq_iff (z_pos n).ne',← z_add,Nat.sub_add_cancel hj]
  have hh := a.bound hn (h.bound n) t (j-n) x hx
  rw [Nat.sub_add_cancel hj,qz] at hh
  rwa [e]

end Offer

end
end R65.Stop
