import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Rational transforms. Instead of a cyclotomic change of scalars, use
2p-1 integer evaluations and recover the two possible ordinary sums for
each residue. The individual interpolation identity follows the coefficient
extraction of OpenAI, openai/math at
d8a83e95f2784780115951f4e26343f0de305676,
lean/OAI/LinearAlgebra/SpectralBooks/Interpolation.lean (Apache-2.0),
specialized here to fixed rational nodes. -/
namespace Word3.Transform

open Polynomial

structure Kernel (G W : Type) [Fintype W] [DecidableEq G] (op : G → G → G) where
  input : W → G → ℚ
  out : G → W → ℚ
  eqn : ∀ a b c, (∑ i, input i a * input i b * out c i) = if op a b = c then 1 else 0

variable {p : ℕ} [NeZero p]

def width (p : ℕ) := 2*(p-1)+1

def node (i : Fin (width p)) : ℚ := i.val

noncomputable def interp (j : ℕ) (i : Fin (width p)) : ℚ :=
  (Lagrange.basis Finset.univ node i).coeff j

omit [NeZero p] in
theorem recover {k : ℕ} (h : k < width p) (j : ℕ) :
    ∑ i : Fin (width p), node i ^ k * interp j i = if k = j then 1 else 0 := by
  have hi : Function.Injective (@node p) := by
    intro i t he
    apply Fin.ext
    simpa [node] using he
  have hd : (X^k : ℚ[X]).degree < (Finset.univ : Finset (Fin (width p))).card := by
    rw [degree_X_pow,Finset.card_univ,Fintype.card_fin]
    exact_mod_cast h
  have he := congrArg (fun f : ℚ[X] => f.coeff j) (Lagrange.eq_interpolate hi.injOn hd)
  simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,eval_pow,eval_X,coeff_X_pow] at he
  simpa only [interp, eq_comm] using he.symm

theorem pair_sum (a b c : ZMod p) :
    a + b = c ↔ a.val+b.val = c.val ∨ a.val+b.val = c.val+p := by
  have a0 := ZMod.val_lt a
  have b0 := ZMod.val_lt b
  have c0 := ZMod.val_lt c
  rw [← (ZMod.val_injective p).eq_iff, ZMod.val_add]
  by_cases ha : a.val+b.val < p
  · rw [Nat.mod_eq_of_lt ha]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

noncomputable def primeAxis (p : ℕ) [NeZero p] :
    Kernel (ZMod p) (Fin (width p)) (· + ·) where
  input i a := node i ^ a.val
  out c i := interp c.val i + interp (c.val+p) i
  eqn a b c := by
    have a0 := ZMod.val_lt a
    have b0 := ZMod.val_lt b
    have hk : a.val+b.val < width p := by unfold width; omega
    simp only [← pow_add,mul_add,Finset.sum_add_distrib,recover hk, pair_sum]
    split_ifs <;> norm_num <;> omega

theorem width_lt (p : ℕ) [NeZero p] : p ≤ width p ∧ width p < 2*p := by
  have := NeZero.pos p
  unfold width
  omega

def sign (a b : Bool) : ℚ := if a && b then -1 else 1

def binary : Kernel Bool Bool Bool.xor where
  input i a := sign i a
  out c i := sign i c / 2
  eqn a b c := by
    cases a <;> cases b <;> cases c <;> norm_num [Fintype.sum_bool, sign]

variable {G W : Type} [Fintype W] [DecidableEq G] {op : G → G → G}

def Kernel.power (K : Kernel G W op) (I : Type) [Fintype I] [DecidableEq I] :
    Kernel (I → G) (I → W) (fun a b i => op (a i) (b i)) where
  input f a := ∏ i, K.input (f i) (a i)
  out c f := ∏ i, K.out (c i) (f i)
  eqn a b c := by
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i j => K.input j (a i) * K.input j (b i) * K.out (c i) j)]
    simp only [K.eqn, Fintype.prod_boole, funext_iff]

def Kernel.pair {H V : Type} [DecidableEq H] [Fintype V] {g : H → H → H}
    (K : Kernel G W op) (L : Kernel H V g) :
    Kernel (G × H) (W × V) (fun a b => (op a.1 b.1, g a.2 b.2)) where
  input f a := K.input f.1 a.1 * L.input f.2 a.2
  out c f := K.out c.1 f.1 * L.out c.2 f.2
  eqn a b c := by
    have h : (if op a.1 b.1 = c.1 ∧ g a.2 b.2 = c.2 then (1:ℚ) else 0) =
        (if op a.1 b.1 = c.1 then 1 else 0) * (if g a.2 b.2 = c.2 then 1 else 0) := by
      by_cases e : op a.1 b.1 = c.1 <;> simp [e]
    simp only [Fintype.sum_prod_type, Prod.ext_iff, h]
    rw [← K.eqn, ← L.eqn, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def Kernel.apply {A B : Type} [Fintype A] [Fintype B]
    (K : Kernel G W op) (a : A → G) (b : B → G) (x : A → ℚ) (y : B → ℚ) (c : G) :=
  ∑ i, (∑ j, x j * K.input i (a j)) * (∑ k, y k * K.input i (b k)) * K.out c i

theorem Kernel.reduce {A B : Type} [Fintype A] [Fintype B]
    (K : Kernel G W op) (a : A → G) (b : B → G) (x : A → ℚ) (y : B → ℚ) (c : G) :
    K.apply a b x y c = ∑ j, ∑ k, if op (a j) (b k) = c then x j * y k else 0 := by
  unfold apply
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (if op (a j) (b k) = c then x j*y k else 0) =
    x j*y k * (if op (a j) (b k) = c then 1 else 0) by simp [mul_ite], ← K.eqn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def xor {I : Type} (a b : I → Bool) : I → Bool := fun i => Bool.xor (a i) (b i)
def walsh (q : ℕ) := binary.power (Fin q)

noncomputable def digits (p d : ℕ) [NeZero p] :
    Kernel (Fin d → ZMod p) (Fin d → Fin (width p)) (· + ·) :=
  (primeAxis p).power (Fin d)

theorem coordinate_size (p d : ℕ) [NeZero p] :
    Fintype.card (Fin d → Fin (width p)) ≤ 2^d * Fintype.card (Fin d → ZMod p) := by
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← mul_pow]
  exact Nat.pow_le_pow_left (width_lt p).2.le d

end Word3.Transform
