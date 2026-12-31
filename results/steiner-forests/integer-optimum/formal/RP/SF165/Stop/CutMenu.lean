import RP.SF165.Stop.GateAlgebra

/-! A comparison offer records the net gain over buying every still new
point as a singleton. Every child gain is usable against arbitrary old
contacts. A removed point may have been paid privately in the comparison. -/

namespace R65.Stop
noncomputable section
open Finset Clock
open scoped Classical

structure Offer (V X : Type) where
  live : Finset V
  amount : ℚ
  tail : ℚ
  gain : X → ℚ

namespace Offer
variable {V X : Type} {A : Flow V X} {r : Offer V X} {Good : Offer V X → Prop}
    {i : V} {B : Finset V} {p l : V → ℚ} {D : ℚ}

def Bound (A : Flow V X) (n : ℕ) (r : Offer V X) : Prop :=
  ∀ t x, r.live ⊆ A.fresh x →
    z n * (r.amount - U n*r.tail) ≤ (A.run t n x).eval r.gain

def Direct (A : Flow V X) (r : Offer V X) (D : ℚ) : Prop :=
  ∃ d : V → ℚ, (∑ v ∈ r.live, d v) ≤ r.amount + D ∧
    ∀ y, r.amount - (∑ v ∈ r.live, d v * (1-mark (v ∈ A.fresh y))) ≤ r.gain y

/-- If the second-place point survives a prefix, any remaining subset of
tails can be kept. The others are charged at full singleton price. -/
structure Splice (Good : Offer V X → Prop) (r : Offer V X)
    (i : V) (B : Finset V) (p l : V → ℚ) (D : ℚ) : Prop where
  second : i ∈ r.live
  tails : B ⊆ r.live
  total : (∑ v ∈ B, p v) = r.tail
  credit : D ≤ ∑ v ∈ B, l v
  split : ∀ R ⊆ B, ∃ (I : Type) (S : Finset I) (f : I → Offer V X),
    (∀ j ∈ S, Good (f j) ∧ (f j).live ⊆ insert i R) ∧
    r.amount - (∑ v ∈ B, (p v - l v)) + (∑ v ∈ R, (p v - l v)) ≤
      ∑ j ∈ S, (f j).amount ∧
    (∑ j ∈ S, (f j).tail) ≤ ∑ v ∈ R, p v ∧
    ∀ y, (∑ j ∈ S, (f j).gain y) ≤ r.gain y

theorem Direct.bound (h : r.Direct A D) (n t : ℕ) (x : X) (hx : r.live ⊆ A.fresh x) :
    z n*r.amount - qz n*D ≤ (A.run t n x).eval r.gain := by
  obtain ⟨d,hd,hl⟩ := h
  refine le_trans ?_ ((A.run t n x).mono hl)
  rw [Mean.sub,Mean.const,Mean.sum]
  have he (v : V) (hv : v ∈ r.live) :
      (A.run t n x).eval (fun y => d v*(1-mark (v ∈ A.fresh y))) = d v*qz n := by
    rw [Mean.mul,Mean.sub,Mean.const,A.alive_at (hx hv)]
    rfl
  rw [sum_congr rfl he,← sum_mul]
  have hh := mul_le_mul_of_nonneg_right hd (qz_nn n)
  unfold qz at *
  linarith only [hh]

/-- Deterministic supplement. Discard coefficients with adverse sign
by voluntarily treating their points as already paid singletons. -/
def benefit (n : ℕ) (p l : V → ℚ) (v : V) := p v - l v - U n * p v

theorem Splice.step (a : Splice Good r i B p l D)
    {n t : ℕ} (ih : ∀ q, Good q → q.Bound A n) {x : X} (hi : i ∈ A.fresh x) :
    z n * (r.amount - (∑ v ∈ B, (p v - l v)) +
      ∑ v ∈ B, max 0 (benefit n p l v) * mark (v ∈ A.fresh x)) ≤
      (A.run t n x).eval r.gain := by
  let R := B.filter fun v => v ∈ A.fresh x ∧ 0 ≤ benefit n p l v
  have he :
      (∑ v ∈ B, max 0 (benefit n p l v) * mark (v ∈ A.fresh x)) =
      ∑ v ∈ R, benefit n p l v := by
    unfold R
    rw [sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ A.fresh x
    · simp only [hv,mark_yes, true_and,mul_one]
      split
      next hp => exact max_eq_right hp
      next hp => exact max_eq_left (not_le.mp hp).le
    simp [hv,mark]
  obtain ⟨I,S,f,hg,hc,ht,hb⟩ := a.split R (filter_subset _ _)
  refine le_trans ?_ ((A.run t n x).mono hb)
  rw [Mean.sum]
  have hr : insert i R ⊆ A.fresh x := insert_subset hi (fun _ h => (mem_filter.mp h).2.1)
  refine le_trans ?_ (sum_le_sum fun j hj => ih _ (hg _ hj).1 t x ((hg _ hj).2.trans hr))
  rw [he,← mul_sum,sum_sub_distrib (s:=S),← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (z_pos n).le
  unfold benefit
  rw [sum_sub_distrib (s:=R),← mul_sum,← add_sub_assoc]
  exact sub_le_sub hc (mul_le_mul_of_nonneg_left ht (U_nn n))

end Offer

end
end R65.Stop
