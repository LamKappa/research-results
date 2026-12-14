import ST.Linear
import ST.Checked

namespace ST.Local
open Kernel
variable {E : Type} {p : Input E} {a b : ℝ}

theorem Input.eval_sub (p : Input E) (f g : ℕ → ℕ → ℚ) :
    p.eval (fun h s => f h s - g h s) = p.eval f - p.eval g := by
  simp only [eval,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

theorem Input.eval_add (p : Input E) (f g : ℕ → ℕ → ℚ) :
    p.eval (fun h s => f h s + g h s) = p.eval f + p.eval g := by
  simp only [eval,Rat.cast_add,add_mul,Finset.sum_add_distrib]

theorem Input.eval_div (p : Input E) (f : ℕ → ℕ → ℚ) (r : ℚ) :
    p.eval (fun h s => f h s / r) = p.eval f / (r:ℝ) := by
  simp only [eval,Rat.cast_mul,Rat.cast_inv,div_eq_mul_inv,Finset.sum_mul, mul_right_comm]

def Sorted (p : Input E) := ∀ i < 8, p.eval (offer 1 i) ≤ p.eval (offer 1 0)

theorem Gain.activate (g : Gain p a b) (hp : p.Short) (hs : Sorted p) :
    Enabled packet start (p.vector a b) := by
  apply enabled_of_line
  intro i hi
  rw [p.line_eq hp]
  by_cases h : i < 12
  · rw [show coef i = offer 1 i by funext _ _;simp only [coef,h,ite_true],
      ite_eq_left (Or.inl h),ite_eq_right (by omega : ¬ (12 ≤ i ∧ i < 24))]
    linarith [g.small i h]
  rw [ite_eq_right (by omega : ¬ (i < 12 ∨ 31 ≤ i ∧ i < 799))]
  by_cases k : i < 24
  · rw [show coef i = offer 3 (i-12) by funext _ _;simp only [coef,h,k,ite_false,ite_true],
      ite_eq_left (by omega : 12 ≤ i ∧ i < 24)]
    linarith [g.large (i-12) (by omega)]
  rw [show coef i = (fun t s => offer 1 (i-23) t s - offer 1 0 t s) by
    funext _ _;simp only [coef,h,k,hi,ite_false,ite_true],p.eval_sub,
    ite_eq_right (by omega : ¬(12 ≤ i ∧ i < 24))]
  linarith [hs (i-23) (by omega)]

theorem Gain.actions (g : Gain p a b) (hp : p.Short) :
    Actions packet (p.vector a b) := by
  intro i hi
  have aux (k) (hk : k<6) (le : p.eval (action i k) ≤ a) :
      Bound (p.vector a b) 1 (packet.bank (31+i*6+k)) := by
    let j := 31+i*6+k
    have h : coef j = action i k := by
      funext t s
      rw [coef,ite_eq_right (by unfold j;omega),ite_eq_right (by unfold j;omega),ite_eq_right (by unfold j;omega),
        ite_eq_left (by unfold j;omega),show (j-31)/6=i by unfold j;omega,
        show (j-31)%6=k by unfold j; omega]
    apply bound_of_line (by omega)
    change line _ j ≤ 0
    rw [p.line_eq hp,h,ite_eq_left (by unfold j;omega : j<12 ∨ 31≤j ∧ j<799),
      ite_eq_right (by unfold j;omega : ¬(12 ≤ j ∧ j < 24))]
    linarith
  obtain ⟨k,hk,h,u⟩ := g.dynamic i hi
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (aux 0 (by decide) h)
  · exact Or.inr (.inl (aux 1 (by decide) h))
  · exact Or.inr (.inr (.inl (aux 2 (by decide) h)))
  · exact Or.inr (.inr (.inr (.inl (aux 3 (by decide) h))))
  exact Or.inr (.inr (.inr (.inr ⟨aux 4 (by decide) h,aux 5 (by decide) (u rfl)⟩)))

theorem Gain.bound_sorted (g : Gain p a b) (hp : p.Short) (hs : Sorted p) :
    (∑ e ∈ p.rows, (beta (p.depth e) : ℝ) * p.price e) ≤
      rate1 * a + rate3 * b := by
  exact p.conclude hp a b (sound table_checked packet_safe
    (fun i _ => p.nn g.left g.right i) (g.actions hp) (g.activate hp hs))
end ST.Local
