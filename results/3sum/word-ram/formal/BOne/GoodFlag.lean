import BOne.Flag
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

/-! Choose a single flag for repeated use in all tensor coordinates.
All averaging and all three budget tests are over natural numbers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne.Flag
open Shell Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem transitive (K : Type) [Field K] [Module K V] {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : V ≃ₗ[K] V, g x = y := by
  let X := LinearEquiv.toSpanNonzeroSingleton K V x hx
  let Y := LinearEquiv.toSpanNonzeroSingleton K V y hy
  obtain ⟨g,h⟩ := Submodule.exists_linearEquiv_restrict_eq (X.symm.trans Y)
  have u := h (X 1)
  rw [LinearEquiv.trans_apply,X.symm_apply_apply] at u
  exact ⟨g,by simpa [X,Y] using u.symm⟩

abbrev allAut (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Fintype V] :
    Fintype (V ≃ₗ[K] V) :=
  Fintype.ofInjective (fun g : V ≃ₗ[K] V => (g : V → V)) (by
    intro g h e
    exact LinearEquiv.ext (congrFun e))

theorem uniform [Fintype (V ≃ₗ[K] V)] {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (f : V → ℕ) :
    ∑ g : V ≃ₗ[K] V, f (g x) = ∑ g : V ≃ₗ[K] V, f (g y) := by
  obtain ⟨g,hg⟩ := transitive K hx hy
  symm
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (by
    intro r
    change f (r y) = f (r (g x))
    rw [hg])

/-- Double counting on the complement of zero. The weaker hypothesis
below only uses a size bound on the entire set, including zero. -/
theorem orbit_sum [Fintype V] [Fintype (V ≃ₗ[K] V)] {x : V} (hx : x ≠ 0) (f : V → ℕ) :
    (Fintype.card V - 1) * (∑ g : V ≃ₗ[K] V, f (g x)) ≤
    Fintype.card (V ≃ₗ[K] V) * ∑ y, f y := by
  let S : Finset V := univ.erase 0
  calc
    _ = ∑ _y ∈ S, ∑ g : V ≃ₗ[K] V, f (g x) := by
      rw [sum_const,smul_eq_mul]
      simp [S,card_erase_of_mem]
    _ = ∑ y ∈ S, ∑ g : V ≃ₗ[K] V, f (g y) :=
      sum_congr rfl fun y hy => uniform hx (mem_erase.mp hy).1 f
    _ ≤ ∑ y, ∑ g : V ≃ₗ[K] V, f (g y) := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      rw [sum_comm]
      have e (g : V ≃ₗ[K] V) : ∑ y, f (g y) = ∑ y, f y :=
        Fintype.sum_equiv g.toEquiv _ f fun _ => rfl
      simp_rw [e]
      simp

variable {J : ℕ}
abbrev Grid (V : Type) (J : ℕ) := Fin J → V
abbrev Change (K V : Type) [Field K] [AddCommGroup V] [Module K V] (J : ℕ) :=
  Grid V J ≃ₗ[K] Grid V J

def depth (g : Change K V J) : Depth (Grid V J) J where
  rank x := position (g x)
  atZero x := by
    change stop (g x) = 0 ↔ _
    rw [stop_zero,map_eq_zero_iff _ g.injective]

theorem depth_neg (g : Change K V J) (x : Grid V J) :
    (depth g).rank (-x) = (depth g).rank x := by
  change position (g (-x)) = _
  rw [map_neg,neg_position]; rfl

theorem coset (g : Change K V J) (i : Level J) (x y : Grid V J) :
    tail i (g x) = tail i (g y) ↔ (depth g).rank (x-y) ≤ i := by
  rw [suffix,←map_sub]
  rfl

private theorem grow {q : ℕ} (hq : 3 ≤ q) (hJ : 1 ≤ J) : J+2 ≤ q^J := by
  induction J, hJ using Nat.le_induction with
  | base => simpa
  | succ t _ ih =>
    rw [pow_succ]
    exact (show t.succ + 2 ≤ (t+2)*3 by omega).trans (Nat.mul_le_mul ih hq)

variable [Fintype V] [Fintype (Change K V J)]
theorem mean_mass (hq : 3 ≤ Fintype.card V) (hJ : 1 ≤ J) (x : Grid V J) :
    ∑ g : Change K V J, Fintype.card V ^ mass ((depth g).rank x) ≤
      Fintype.card (Change K V J) * (J+2) := by
  by_cases h : x = 0
  · subst x
    simp [mass,((depth _).atZero 0).mpr rfl]
    exact Nat.le_mul_of_pos_right _ (by omega)
  let f := fun x : Grid V J => Fintype.card V ^ mass (position x)
  let n := Fintype.card (Grid V J)
  have hn : J+2 ≤ n := by simpa [n,Grid] using grow hq hJ
  have eq : (J+1)*n ≤ (n-1)*(J+2) := by
    have e : (n-1)*(J+2)+(J+2) = n*(J+2) := by
      rw [← Nat.succ_mul,show (n-1).succ = n by omega]
    nlinarith only [e,hn]
  have u := (orbit_sum (K:=K) h f).trans (Nat.mul_le_mul_left _
    ((total_mass (J:=J) V).trans eq))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n-1 by omega)
  exact u.trans_eq (by ring)

theorem mean_price (hq : 3 ≤ Fintype.card V) (hJ : 1 ≤ J) (A : Grid V J → ℕ) :
    ∑ g : Change K V J, (depth g).priced (Fintype.card V) A ≤
      Fintype.card (Change K V J) * ((J+2) * ∑ x, A x) := by
  unfold Depth.priced
  rw [sum_comm,← mul_assoc,mul_sum]
  exact sum_le_sum fun x _ => by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (mean_mass hq hJ x)

end BOne.Flag
