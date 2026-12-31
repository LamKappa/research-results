import BOne.VariableSum

/-! Charged scalar sums over a variable-dimensional grid. The
receipt accounts for the actual cost assigned to each grid point. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
namespace BOne.Arrays
open Word3 Word3.Ram Finset
variable {X A : Type} [Fintype A] {r : ℕ} {C : Context X}
    {d S : X → ℕ}
    {f : (x : X) → (Fin (d x) → A) → ℤ}
    {T : (x : X) → (Fin (d x) → A) → ℕ}

def Cases (C : Context X) (d S : X → ℕ)
    (T : (x : X) → (Fin (d x) → A) → ℕ)
    (f : (x : X) → (Fin (d x) → A) → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ j : (y : Y) → Fin (d (π y)) → A, Series E (N:=d ∘ π) j →
      Scalar E (S ∘ π) (fun y => T (π y) (j y)) (fun y => f (π y) (j y))

theorem Cases.sum (h : Cases C d S T f) (e : A ≃ Fin r) (hr : 0 < r) (w : Width C d) :
    Scalar C (fun x => 1+(1+S x)) (fun x => 1+∑ z, (T x z+3)) (fun x => ∑ z, f x z) := by
  let v := fun x (i : Fin (r^d x)) => (Numbering.vectors e (d x)).symm i
  let t := fun x i => T x (v x i)
  let g := fun x i (_ : Fin 1) => f x (v x i)
  have a : Various C S (M:=fun _ => 1) t g := by
    intro Y E π p j hj
    exact h p _ (unpack e hr (w.pull p) j hj)
  have q := a.sum (w.capacity r) (.const C 1)
  refine (q.enlarge (W:=fun x => 1+(1+S x)) (L:=fun x => 1+∑ z, (T x z+3))
    (fun _ => le_rfl) ?_).replace ?_
  · intro x
    exact (congrArg (fun k => 1+k) (Equiv.sum_comp (Numbering.vectors e (d x)).symm
      (fun z => T x z+3))).le
  · exact fun x _ => Equiv.sum_comp (Numbering.vectors e (d x)).symm (f x)

end BOne.Arrays
