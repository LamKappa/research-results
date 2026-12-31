import BOne.MixedSum
import BOne.ScatterGuard

/-! Whole-grid and mixed-radix loops feeding a shared output.
The small lookup cost for visiting even a rejected item is included. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8500
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N M S T W L : X → ℕ} {f g a : (x : X) → Fin (M x) → ℤ}

open Finset
namespace Deposit
variable {A : Type} [Fintype A] {d : X → ℕ}
    {fee : (x : X) → (Fin (d x) → A) → ℕ}
    {q : (x : X) → (Fin (d x) → A) → Fin (M x) → ℤ}

theorem indexed {J : X → Type} [∀ x, Fintype (J x)] {t : (x : X) → J x → ℕ}
    {h : (x : X) → J x → Fin (M x) → ℤ} (n : NatFast C N)
    (p : (x : X) → Fin (N x) ≃ J x)
    (j : Jobs C S (N:=N) (M:=M) (fun x i => t x (p x i)) (fun x i => h x (p x i))) :
    Adds C S (fun x => Fintype.card (J x)+∑ i, t x i) (M:=M) (fun x k => ∑ i, h x i k) := by
  refine ((j.sum n).enlarge (fun _ => le_rfl) ?_).replace ?_
  · intro x
    apply le_of_eq
    rw [feeSum,sum_add_distrib,Equiv.sum_comp (p x) (t x),sum_const,card_univ,
      smul_eq_mul,mul_one,Fintype.card_congr (p x),add_comm]
  · exact fun x k => Equiv.sum_comp (p x) (fun i => h x i k)

def All (C : Context X) (d S : X → ℕ) {M : X → ℕ}
    (fee : (x : X) → (Fin (d x) → A) → ℕ)
    (q : (x : X) → (Fin (d x) → A) → Fin (M x) → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ i : (y : Y) → Fin (d (π y)) → A, Series E (N:=d ∘ π) i →
      Adds E (S ∘ π) (fun y => fee (π y) (i y)) (M:=M ∘ π) (fun y => q (π y) (i y))

theorem All.sum [Nonempty A] (h : All C d S fee q) (w : Width C d) :
    Adds C S (fun x => Fintype.card (Fin (d x) → A)+∑ j, fee x j)
      (M:=M) (fun x k => ∑ j, q x j k) := by
  refine indexed (t:=fee) (h:=q) (w.capacity (Fintype.card A))
    (fun x => (Numbering.vectors (Fintype.equivFin A) _).symm) ?_
  intro Y E π e i hi
  exact h e _ (unpack (Fintype.equivFin A) Fintype.card_pos (w.pull e) i hi)

theorem mixed (F : A → Type) [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)]
    {v : (x : X) → Fin (d x) → A} (w : Width C d) (g : Series C v)
    {t : (x : X) → Mixed.Family F (v x) → ℕ}
    {q : (x : X) → Mixed.Family F (v x) → Fin (M x) → ℤ}
    (h : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      ∀ j : (y : Y) → Mixed.Family F (v (π y)),
        Series E (N:=d ∘ π) (fun y => Mixed.pair F (v (π y)) (j y)) →
        Adds E (S ∘ π) (fun y => t (π y) (j y)) (M:=M ∘ π) (fun y => q (π y) (j y))) :
    Adds C S (fun x => Fintype.card (Mixed.Family F (v x))+∑ j, t x j)
      (M:=M) (fun x k => ∑ j, q x j k) := by
  refine indexed (t:=t) (h:=q) (Mixed.width_read F w g) (fun _ => Mixed.vectors F _) ?_
  intro Y E π e i hi
  exact h e _ (Mixed.lift F (w.pull e) (g.pull e) hi)

end Deposit
end BOne.Arrays
