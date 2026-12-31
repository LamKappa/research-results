import BOne.Fork

/-! Store and use the scalar result of a whole subprogram.
Extra work for scaling a vector includes reading and overwriting
all of its entries. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {N M S T W L : X → ℕ}
    {f : (x : X) → Fin (M x) → ℤ} {g : (x : X) → Fin (N x) → ℤ}
    {a : X → ℤ}

def single (a : X → ℤ) (x : X) (_ : Fin 1) := a x

abbrev Scalar (C : Context X) (S T : X → ℕ) (a : X → ℤ) :=
  Paid C S T (M:=fun _ => 1) (single a)

theorem scalar (h : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Linear E (L ∘ π) (a ∘ π)) :
    Scalar C (fun _ => 1) (fun x => L x+1) a := by
  have e : Eval C (fun _ => 1) L (single a) := fun ⦃_ _ _⦄ u _ _ => h u
  exact (e.paid (.const C 1)).enlarge (fun _ => le_rfl) (fun _ => (one_mul _).le)

theorem one (h : Fill.Local C (fun _ => 1) (single a)) : Ram.Fast C a :=
  h C.self (fun _ => (0:Fin 1)) (.const C 0)

theorem Scalar.bind (h : Scalar C S T a) (hw : NatFast C W)
    (next : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Ram.Fast E (a ∘ π) →
      Paid E (W ∘ π) (L ∘ π) (M:=N ∘ π) (fun y => g (π y))) :
    Paid C (fun x => W x+S x) (fun x => T x+L x) g := by
  refine Paid.use h (L:=L) hw ?_
  intro Y E π e read
  exact next e (one (a:=a ∘ π) read)

theorem Paid.map (h : Paid C S T f) (n : NatFast C N)
    (next : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Fill.Local E (M ∘ π) (fun y => f (π y)) →
      Fill.Local E (N ∘ π) (fun y => g (π y))) :
    Paid C (fun x => N x+S x) (fun x => T x+N x) g := by
  refine h.use (L:=N) n ?_
  intro Y E π e read
  exact paid (e.nat n) (next e read)

theorem Paid.multiply (h : Paid C S T f) (n : NatFast C M) (b : Ram.Fast C a) :
    Paid C (fun x => M x+S x) (fun x => T x+M x) (M:=M) (fun x i => a x * f x i) := by
  refine h.map n ?_
  intro Y E π e r Z H ρ t i hi
  exact ((e.chain t).value b).mul (r t i hi)

end BOne.Arrays
