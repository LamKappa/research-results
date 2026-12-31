import BOne.IntervalSelect

/-! Output-sensitive scatter. Individual hits may have arbitrary
destinations or zero weight. Each qualifying index is visited once. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace BOne.Interval
open Word3 Word3.Ram BOne.Arrays Finset
variable {X : Type} {C : Context X} {N d M : X → ℕ}
  {P : (x : X) → Fin (N x) → Prop} [∀ x, DecidablePred (P x)]
  {f : (x : X) → Fin (N x) → Fin (M x) → ℤ}

def events {N M : X → ℕ} (P : (x : X) → Fin (N x) → Prop)
    [∀ x, DecidablePred (P x)] (f : (x : X) → Fin (N x) → Fin (M x) → ℤ)
    (x : X) (j : Fin (M x)) := ∑ i ∈ population (P x), f x i j

theorem Counts.emit (h : Counts C N d P)
    (body : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      ∀ i : (y : Y) → Fin (N (π y)), NatFast E (fun y => (i y).val) →
      (∀ y, P (π y) (i y)) →
        Adds E (fun _ => 0) (fun _ => 1) (M:=M ∘ π) (fun y => f (π y) (i y))) :
    Adds C (fun _ => 0) (fun x => (population (P x)).card) (events P f) := by
  let r := fun x (j : Fin (population (P x)).card) => member (P x) (h.bound x) j
  let amt := fun x => (population (P x)).card
  have jobs : Deposit.Jobs C (fun _ => 0) (M:=M) (N:=amt)
      (fun _ _ => 1) (fun x j => f x (r x j)) := by
    intro Y E π e j hj
    exact body e (fun y => r (π y) (j y)) ((h.pull e).select j hj)
      (fun _ => accepts _ _ _)
  refine ((jobs.sum h.number).factor (L:=amt) 2 ?_).replace ?_
  · intro x
    simp [Deposit.feeSum,Nat.mul_comm]
  intro x j
  change ∑ i, f x (r x i) j = ∑ i ∈ population (P x), f x i j
  rw [←Finset.sum_attach (population (P x))]
  exact Equiv.sum_comp (order (P x) (h.bound x)).symm (fun i => f x i.1 j)

end BOne.Interval
