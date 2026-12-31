import BOne.PaidUse

/-! Sum a family of vector outputs indexed by all words over a
fixed alphabet. Only the sum and one member are live. -/
set_option autoImplicit false
set_option maxHeartbeats 570000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X A : Type} [Fintype A] {r : ℕ} {C : Context X}
    {N M d S T : X → ℕ}
    {f : (x : X) → (Fin (d x) → A) → Fin (N x) → ℤ}

def Items (C : Context X) (d S T : X → ℕ) {N : X → ℕ}
    (f : (x : X) → (Fin (d x) → A) → Fin (N x) → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ j : (y : Y) → Fin (d (π y)) → A, Series E (N:=d ∘ π) j →
      Paid E (S ∘ π) (T ∘ π) (M:=N ∘ π) (fun y => f (π y) (j y))

theorem Items.run (h : Items C d S T f) (e : A ≃ Fin r) (hr : 0 < r)
    (w : Width C d) (n : NatFast C N) (s : ∀ x, N x ≤ S x) :
    Paid C (sumSpace N S) (sumCost (fun x => r^d x) N T)
      (M:=N) (fun x i => ∑ j, f x j i) := by
  let g := fun x (z : Fin (r^d x)) => f x ((Numbering.vectors e _).symm z)
  have each : Each C S T (N:=fun x => r^d x) (M:=N) g := by
    intro Y E π u i hi
    exact h u _ (unpack e hr (w.pull u) i hi)
  exact (each.sum (w.capacity _) n s).replace fun x i =>
    Equiv.sum_comp (Numbering.vectors e (d x)).symm (fun v => f x v i)

theorem Items.bound (h : Items C d S T f) (e : A ≃ Fin r) (hr : 0 < r)
    (w : Width C d) (n : NatFast C N) (s : ∀ x, N x ≤ S x)
    (t : ∀ x, N x ≤ T x) (pos : ∀ x, 0 < T x) :
    Paid C (sumSpace N S) (fun x => r^d x*T x) (M:=N) (fun x i => ∑ j, f x j i) := by
  refine (h.run e hr w n s).factor 5 ?_
  intro x
  dsimp only [sumCost]
  have u : N x ≤ r^d x*T x := (t x).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hr))
  have a : T x + N x + N x+1 ≤ 4*T x := by have := t x;have := pos x;omega
  have b := Nat.mul_le_mul_left (r^d x) a
  rw [Nat.mul_left_comm (r^d x) 4] at b
  omega

end BOne.Arrays
