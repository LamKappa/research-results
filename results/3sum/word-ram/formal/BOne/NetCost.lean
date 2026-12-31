import BOne.ScatterGuard

/-! Produce two physical arrays and subtract with one more sweep.
The second array uses the charged in-place accumulator. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8500
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N M S T W L : X → ℕ} {f g a : (x : X) → Fin (M x) → ℤ}

theorem difference (n : NatFast C M) (s : NatFast C S)
    (p : Paid C S T f) (q : Adds C S L g)
    (le : ∀ x, M x ≤ S x) (use₁ : ∀ x, L x ≤ T x) (use₂ : ∀ x, M x ≤ T x) :
    Paid C (fun x => 4*S x) T (M:=M) (fun x i => f x i - g x i) := by
  let w := fun x => M x+(M x+S x)
  let u := fun x => M x+L x+M x
  have body : Paid C (fun x => w x+S x) (fun x => T x+u x)
      (M:=M) (fun x i => f x i - g x i) := by
    refine p.use (W:=w) (L:=u) (n.add (n.add s)) ?_
    intro Y E π e v
    refine ((q.pay n).pull e).map (e.nat n) ?_
    intro Z H ρ a r A G σ b j hj
    exact (v (a.chain b) j hj).sub (r b j hj)
  refine (body.factor (L:=T) 4 ?_).enlarge ?_ (fun _ => le_rfl)
  · intro x;unfold u;have := use₁ x;have := use₂ x;omega
  · intro x;unfold w;have := le x;omega

end BOne.Arrays
