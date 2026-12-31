import BOne.GoodFlag

/-! A simultaneous good flag, with the same factor at every tensor power.
The three costs may be the constant function, view counts and completion
counts. A zero budget forces that function to vanish identically. -/
open scoped Classical
set_option autoImplicit false
open Finset

namespace BOne
variable {I : Type} [Fintype I] [Nonempty I]

omit [Nonempty I] in
private theorem project_cost (f : I → ℕ) (u : ℕ)
    (h : ∑ i, f i ≤ Fintype.card I * u) (i : I)
    (small : f i ≤ 3 * max u 1) : f i ≤ 3*u := by
  by_cases hu : u = 0
  · subst u; simp only [mul_zero] at h ⊢
    exact (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h
  · simpa [max_eq_left (by omega : 1 ≤ u)] using small

theorem select_three (f g h : I → ℕ) {a b c : ℕ}
    (ha : ∑ i, f i ≤ Fintype.card I * a) (hb : ∑ i, g i ≤ Fintype.card I * b)
    (hc : ∑ i, h i ≤ Fintype.card I * c) :
    ∃ i, f i ≤ 3*a ∧ g i ≤ 3*b ∧ h i ≤ 3*c := by
  let A := max a 1
  let B := max b 1
  let C := max c 1
  have pA : 0 < A := by unfold A;omega
  have pB : 0 < B := by unfold B;omega
  have pC : 0 < C := by unfold C;omega
  let F := fun i => f i * (B*C) + g i * (A*C) + h i * (A*B)
  have H : ∑ i, F i ≤ ∑ _i : I, 3*A*B*C := by
    simp only [F,sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,card_univ]
    have e₁ := Nat.mul_le_mul_right (B*C) (ha.trans (Nat.mul_le_mul_left _ (le_max_left a 1)))
    have e₂ := Nat.mul_le_mul_right (A*C) (hb.trans (Nat.mul_le_mul_left _ (le_max_left b 1)))
    have e₃ := Nat.mul_le_mul_right (A*B) (hc.trans (Nat.mul_le_mul_left _ (le_max_left c 1)))
    exact (Nat.add_le_add (Nat.add_le_add e₁ e₂) e₃).trans_eq (by unfold A B C;ring)
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty H
  unfold F at hi
  refine ⟨i,project_cost f a ha i ?_,project_cost g b hb i ?_,project_cost h c hc i ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pB pC)
    change f i*(B*C) ≤ 3*A*(B*C)
    rw [show 3*A*(B*C) = 3*A*B*C by ring];omega
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pA pC)
    change g i*(A*C) ≤ 3*B*(A*C)
    rw [show 3*B*(A*C) = 3*A*B*C by ring];omega
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pA pB)
    change h i*(A*B) ≤ 3*C*(A*B)
    rw [show 3*C*(A*B) = 3*A*B*C by ring];omega

namespace Flag
open Shell

variable {J : ℕ} {V : Type} [AddCommGroup V] [Fintype V]

def Good (D : Depth (Grid V J) J) (A : Grid V J → ℕ) :=
  D.priced (Fintype.card V) A ≤ 3*((J+2)* ∑ x, A x)

theorem good_flag (K : Type) [Field K] [Module K V] (hq : 3 ≤ Fintype.card V) (hJ : 1 ≤ J)
    (A B C : Grid V J → ℕ) :
    ∃ g : Change K V J, Good (depth g) A ∧ Good (depth g) B ∧ Good (depth g) C := by
  let : Fintype (Change K V J) := allAut K _
  let : Nonempty (Change K V J) := ⟨LinearEquiv.refl _ _⟩
  exact select_three _ _ _ (mean_price (K:=K) hq hJ A)
    (mean_price (K:=K) hq hJ B) (mean_price (K:=K) hq hJ C)

theorem Good.tensor {D : Depth (Grid V J) J} {A : Grid V J → ℕ} (ha : Good D A)
    (b s : ℕ) :
    (Fintype.card V)^(b*s) * (∑ d ∈ D.live (b*s) s, ∏ k, A (d k)) ≤
      (3*((J+2)* ∑ x, A x))^s :=
  (D.support_bound _ _ Fintype.card_pos A).trans (Nat.pow_le_pow_left ha _)

theorem simultaneously (K : Type) [Field K] [Module K V] (hq : 3 ≤ Fintype.card V) (hJ : 1 ≤ J)
    (A B : Grid V J → ℕ) :
    ∃ g : Change K V J, ∀ b s : ℕ,
      let U := (depth g).live (b*s) s
      (Fintype.card V)^(b*s) * U.card ≤ (3*((J+2)*(Fintype.card V)^J))^s ∧
      (Fintype.card V)^(b*s) * (∑ d ∈ U, ∏ k, A (d k)) ≤ (3*((J+2)* ∑ x, A x))^s ∧
      (Fintype.card V)^(b*s) * (∑ d ∈ U, ∏ k, B (d k)) ≤ (3*((J+2)* ∑ x, B x))^s := by
  obtain ⟨g,h0,hA,hB⟩ := good_flag K hq hJ (fun _ => 1) A B
  exact ⟨g,fun b s => ⟨by simpa [Grid] using h0.tensor b s,hA.tensor b s,hB.tensor b s⟩⟩

end Flag
end BOne
