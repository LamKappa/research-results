import Word3.RankMenu
import Word3.RankSelect
import Mathlib.Data.Fin.VecNotation

/-! The collision trials need arbitrary prescribed values. A linear
polynomial menu on an augmented digit vector covers both affine tests.
The very same sample must serve all records in a trial. -/
noncomputable section
set_option autoImplicit false
namespace BOne.Menu
open Finset Word3.Rank
open scoped Classical

variable {M Z : Type} [Fintype M] {p d K : ℕ} [Fact p.Prime]

structure Uniform (f : M → Z → ZMod p) : Prop where
  single : ∀ z a (s : Finset M), (∀ m ∈ s, f m z = a) →
    s.card * p ≤ 2 * Fintype.card M
  pair : ∀ z z' a b (s : Finset M), z ≠ z' →
    (∀ m ∈ s, f m z = a ∧ f m z' = b) → s.card * p^2 ≤ 2 * Fintype.card M

theorem single {f : M → Row p d} (hf : Balanced f K) (hK : 1 ≤ K)
    {x : Dig p d} (hx : x ≠ 0) (a : ZMod p)
    (s : Finset M) (h : ∀ m ∈ s, f m x = a) :
    s.card*p ≤ 2*Fintype.card M := by
  let v := fun _ : Fin 1 => x
  have li : LinearIndependent (ZMod p) v := linearIndependent_unique_iff.mpr hx
  have H := hf (Fin 1) v (by simpa using hK) li (fun _ => a)
  have he : s ⊆ univ.filter (fun m => (f m : Dig p d → ZMod p) ∘ v = fun _ => a) :=
    fun m hm => mem_filter.mpr ⟨mem_univ _,funext fun _ => h m hm⟩
  simp only [Fintype.card_fin,pow_one] at H
  exact (Nat.mul_le_mul_right _ (card_le_card he)).trans H

theorem pair {f : M → Row p d} (hf : Balanced f K) (hK : 2 ≤ K)
    {x y : Dig p d} (li : LinearIndependent (ZMod p) ![x,y]) (a b : ZMod p)
    (s : Finset M) (h : ∀ m ∈ s, f m x = a ∧ f m y = b) :
    s.card * p^2 ≤ 2*Fintype.card M := by
  have H := hf (Fin 2) ![x,y] (by simpa using hK) li ![a,b]
  have he : s ⊆ univ.filter (fun m => (f m : Dig p d → ZMod p) ∘ ![x,y] = ![a,b]) := by
    intro m hm
    refine mem_filter.mpr ⟨mem_univ _,funext fun i => ?_⟩
    fin_cases i
    · exact (h m hm).1
    · exact (h m hm).2
  rw [Fintype.card_fin] at H
  exact (Nat.mul_le_mul_right _ (card_le_card he)).trans H

def homogenize (x : Dig p d) : Dig p (d+1) :=
  Fin.cons 1 x

theorem homog_at (x : Dig p d) : homogenize x 0 = 1 := rfl

theorem homog_nonzero (x : Dig p d) : homogenize x ≠ 0 :=
  by
    intro h
    have hz := congrFun h 0
    rw [homog_at] at hz
    exact one_ne_zero hz

theorem independent {x y : Dig p d} (h : x ≠ y) :
    LinearIndependent (ZMod p) ![homogenize x,homogenize y] := by
  rw [linearIndependent_fin2]
  refine ⟨homog_nonzero y,?_⟩
  intro c he
  change c • homogenize y = homogenize x at he
  have hc := congrFun he 0
  simp only [Pi.smul_apply,homog_at,smul_eq_mul,mul_one] at hc
  rw [hc,one_smul] at he
  exact h (funext fun i => by simpa [homogenize] using congrFun he.symm i.succ)

theorem affine (e : Z ↪ Dig p d) {f : M → Row p (d+1)}
    (hf : Balanced f K) (hK : 2 ≤ K) :
    Uniform (fun m z => f m (homogenize (e z))) where
  single z a s h := single hf (by omega) (homog_nonzero _) a s h
  pair z w a b s h e' := pair hf hK (independent (e.injective.ne h)) a b s e'

theorem polynomial {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    {ρ : F →ₗ[ZMod p] ZMod p} (hρ : ∃ a, ρ a ≠ 0)
    (hF : p^4 * (d+1) ≤ Fintype.card F) (e : Z ↪ Dig p d) :
    Uniform (fun m z => polynomialRows ρ m (homogenize (e z))) :=
  affine e (polynomialRows_balanced (K:=2) hρ hF) le_rfl

end BOne.Menu
