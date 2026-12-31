import BOne.SumDeposits

/-! A grid filtered before calling the more expensive body. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8500
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N M S T W L : X → ℕ} {f g a : (x : X) → Fin (M x) → ℤ}

open Finset
namespace Deposit
variable {A : Type} [Fintype A] [Nonempty A] {d : X → ℕ}
    {fee : (x : X) → (Fin (d x) → A) → ℕ}
    {q : (x : X) → (Fin (d x) → A) → Fin (M x) → ℤ}

theorem All.filter (h : All C d S fee q) (w : Width C d)
    (U : (x : X) → Finset (Fin (d x) → A)) [∀ x, DecidableEq (Fin (d x) → A)]
    (check : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      ∀ i : (y : Y) → Fin (d (π y)) → A, Series E (N:=d ∘ π) i →
        Tests E (fun y => i y ∈ U (π y))) :
    Adds C S (fun x => Fintype.card (Fin (d x) → A)+∑ j ∈ U x, fee x j)
      (M:=M) (fun x k => ∑ j ∈ U x, q x j k) := by
  have jobs : All C d S (fun x i => if i ∈ U x then fee x i else 0) (M:=M)
      (fun x i k => if i ∈ U x then q x i k else 0) := by
    intro Y E π e i hi
    exact (h e i hi).guard (check e i hi)
  refine ((jobs.sum w).enlarge (fun _ => le_rfl) ?_).replace ?_
  · intro x
    simp only [←sum_filter,filter_mem_eq_inter,univ_inter,le_refl]
  · intro x k
    simp only [←sum_filter,filter_mem_eq_inter,univ_inter]

end Deposit
end BOne.Arrays
