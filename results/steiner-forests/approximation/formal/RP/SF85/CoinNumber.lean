import RP.SF85.Random

namespace R85

theorem exact_width (m : ℕ) : bits m = widthOf (need m) := by
  refine le_antisymm ?_ ((width_iff _ _).mpr (bits_minimal m).1)
  by_contra h
  exact ((bits_minimal m).2 _ (Nat.lt_of_not_ge h)).not_ge ((width_iff _ _).mp le_rfl)

theorem bits_mono {j k : ℕ} (h : j ≤ k) : bits j ≤ bits k := by
  rw [exact_width j,width_iff]
  have he : need j ≤ need k := Nat.add_le_add (Nat.mul_le_mul_left _ h)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h)
  exact he.trans (bits_minimal _).1

namespace Program
variable {E : Type} [DecidableEq E] (a : Program E)

theorem budget (K : ℕ) (h : ∀ P, (a.book P).count ≤ K) (n : ℕ) (P : Finset E) :
    (a.random n P).consumes (n * bits K) := by
  induction n generalizing P with
  | zero => trivial
  | succ n ih =>
    have hb := bits_mono (h P)
    rw [random,Lottery.consumes,Nat.succ_mul]
    refine ⟨by omega,?_⟩
    intro j
    cases (a.book P).draw j with
    | none => trivial
    | some i =>
      simp only [Lottery.budget_image]
      exact Lottery.budget_mono _ (ih (a.nextSet P i)) (by omega)

end Program
end R85

