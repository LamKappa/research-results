import BOne.OneWord

/-! Combining two computed scalars. Both computations run on
the original inputs and the first result survives the second. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {S R T : X → ℕ} {a b c : X → ℤ}
  {f g h : X → ℕ}

def together (S R : X → ℕ) (x : X) := 1+R x+S x

theorem together_fast (s : NatFast C S) (r : NatFast C R) : NatFast C (together S R) :=
  ((NatFast.const _ 1).add r).add s

theorem pair (ha : Scalar C S T a) (hb : Scalar C R T b) (r : NatFast C R)
    (pos : ∀ x, 0 < T x)
    (op : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Ram.Fast E (a ∘ π) → Ram.Fast E (b ∘ π) → Ram.Fast E (c ∘ π)) :
    Scalar C (together S R) T c := by
  refine Paid.factor (T:=fun x => T x+(T x+1)) ?_ 3 (fun x => by have := pos x;omega)
  refine Scalar.bind (L:=fun x => T x+1) ha ((NatFast.const _ 1).add r) ?_
  intro Y E π e sa
  refine Scalar.bind (a:=b ∘ π) (W:=fun _ => 1) (L:=fun _ => 1) (hb.pull e)
    (NatFast.const E 1) ?_
  intro Z H ρ j sb
  have m := op (e.chain j) (j.value sa) sb
  exact paid (.const _ 1) (fun u _ _ => u.value m)

abbrev Num (C : Context X) (S T : X → ℕ) (f : X → ℕ) :=
  Scalar C S T (fun x => (f x:ℤ))

theorem combine (a : Num C S T f) (b : Num C R T g) (r : NatFast C R)
    (pos : ∀ x, 0 < T x)
    (op : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      NatFast E (f ∘ π) → NatFast E (g ∘ π) → NatFast E (h ∘ π)) :
    Num C (together S R) T h := by
  refine pair a b r pos ?_
  intro Y E π e sa sb
  exact op e sa sb

theorem compare (a : Num C S T f) (b : Num C R T g) (r : NatFast C R)
    (pos : ∀ x, 0 < T x) (factor : ℕ) :
    Num C (together S R) T (fun x => boolNat (f x*factor ≤ 8*1*g x)) := by
  refine combine a b r pos ?_
  intro Y E π e u v
  have t : Tests E (fun y => 8*1*g (π y) < f (π y)*factor) :=
    ((NatFast.const E (8*1)).mul v).lt (u.mul (.const _ _))
  exact (Tests.change (Q:=fun y => f (π y)*factor ≤ 8*1*g (π y))
    t.not fun _ => Nat.not_lt)

end BOne.Arrays
