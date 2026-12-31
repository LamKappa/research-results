import BOne.LayerFrequency
import BOne.Prefix

/-! Regroup adjacent letters so a fixed-power decomposition can be
applied to arbitrary, not necessarily decomposable, inputs. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
open scoped Classical
namespace BOne.Prefix
open Finset Word3 Word3.IntegerTable

variable {X Y Z : Type} {k n a b r : ℕ}

def group (k n : ℕ) (X : Type) :
    (Fin (n*k) → X) ≃ (Fin n → Fin k → X) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv x := funext fun i => congrArg x ((finProdFinEquiv (m:=n) (n:=k)).apply_symm_apply i)
  right_inv x := by funext i j;simp

theorem product (T : X → Y → Z → ℚ) (x : Fin (n*k) → X) (o : Fin (n*k) → Y)
    (z : Fin (n*k) → Z) :
    Table.lift (Table.lift T) (group k n X x) (group k n Y o) (group k n Z z) =
    Table.lift T x o z := by
  unfold Table.lift
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv finProdFinEquiv _ _ fun _ => rfl

variable [Fintype X] [Fintype Z]

def input (k n : ℕ) (x : (Fin (n*k) → X) → ℤ) : (Fin n → Fin k → X) → ℤ :=
  x ∘ (group k n X).symm

theorem bilinear (T : X → Y → Z → ℚ) (o : Fin (n*k) → Y)
    {x : (Fin (n*k) → X) → ℤ} {z : (Fin (n*k) → Z) → ℤ}
    {u : (Fin (n*k) → X) → ℚ} {v : (Fin (n*k) → Z) → ℚ}
    {l h : ℚ} (hu : ∀ i, (x i:ℚ) = l*u i) (hv : ∀ i, (z i:ℚ) = h*v i) :
    IntegerTable.sum (Table.lift T) (input k n x) (input k n z) (group k n Y o) =
      l*h*Round.multiply T o u v := by
  unfold Round.multiply
  simp only [mul_sum]
  symm
  refine Fintype.sum_equiv (group k n X) _ _ fun i => ?_
  refine Fintype.sum_equiv (group k n Z) _ _ fun j => ?_
  simp only [input,Function.comp_apply,Equiv.symm_apply_apply,hu,hv,product]
  unfold Table.lift
  ring

abbrev Matrix (X Y Z : Type) (k r : ℕ) :=
  Square (Fin k → X) (Fin k → Y) (Fin k → Z) r

def runSum (S : Matrix X Y Z k r) (a b : ℕ)
    (x : (Fin ((a+b)*k) → X) → ℤ) (z : (Fin ((a+b)*k) → Z) → ℤ)
    (o : Fin ((a+b)*k) → Y) : ℤ :=
  let split := (Fin.appendEquiv a b).symm (group k (a+b) Y o)
  ∑ t : Kron.Index r a, lead S t split.1 *
    tailSum S t (input k (a+b) x) (input k (a+b) z) split.2

theorem scaled (S : Matrix X Y Z k r) {T : X → Y → Z → ℚ} (hs : S.Valid (Table.lift T))
    (o : Fin ((a+b)*k) → Y) {x : (Fin ((a+b)*k) → X) → ℤ}
    {z : (Fin ((a+b)*k) → Z) → ℤ} {u : (Fin ((a+b)*k) → X) → ℚ}
    {v : (Fin ((a+b)*k) → Z) → ℚ} {l h : ℚ}
    (hu : ∀ i, (x i:ℚ) = l*u i) (hv : ∀ i, (z i:ℚ) = h*v i) :
    (runSum S a b x z o : ℚ) =
      (S.scale:ℚ)^(a+b) * (l*h*Round.multiply T o u v) := by
  let q := group k (a+b) Y o
  let e := Fin.appendEquiv a b (α:=Fin k → Y)
  have eq : Fin.append (e.symm q).1 (e.symm q).2 = q := e.apply_symm_apply q
  unfold runSum
  dsimp only
  rw [split,eq,exact_scaled S hs]
  exact congrArg (fun w => (S.scale:ℚ)^(a+b) * w) (bilinear T o hu hv)

end BOne.Prefix
