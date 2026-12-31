import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Cast.Order

/-! Diagonalize the first-hit recurrence in the containment basis. -/
namespace DD.Clock
open Finset
variable {V I K : Type} [DecidableEq V]
section
variable [CommRing K] (q : Finset V → K)

def coeff (A : Finset V) : K :=
  ∑ B ∈ A.powerset, (-1 : K) ^ (A \ B).card * q B

@[simp] theorem coeff_empty : coeff q ∅ = q ∅ := by simp [coeff]

theorem coeff_insert (u : V) {A : Finset V} (hu : u ∉ A) :
    coeff q (insert u A) = coeff (fun B => q (insert u B)) A - coeff q A := by
  unfold coeff
  rw [sum_powerset_insert hu, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun B hB => ?_
  have ub : u ∉ B := fun h => hu ((mem_powerset.mp hB) h)
  have a : u ∉ A \ B := fun h => hu (mem_sdiff.mp h).1
  have b : insert u A \ insert u B = A \ B := by
    ext i
    by_cases hi : i = u
    · subst i; simp [hu]
    · simp [hi]
  rw [insert_sdiff_of_notMem _ ub,card_insert_of_notMem a,pow_succ,b]
  ring

theorem recover (A : Finset V) : ∑ B ∈ A.powerset, coeff q B = q A := by
  induction A using Finset.induction_on generalizing q with
  | empty => simp
  | @insert u A hu ih =>
    rw [sum_powerset_insert hu, ← sum_add_distrib]
    refine (sum_congr rfl (g := fun B => coeff (fun C => q (insert u C)) B) ?_).trans
      (ih (fun B => q (insert u B)))
    intro B hB
    rw [coeff_insert q u (fun h => hu ((mem_powerset.mp hB) h))]
    ring
end

variable [Field K] (J : Finset I) (G : I → Finset V) (x : I → K)
def mu (A : Finset V) : K :=
  ∑ i ∈ J, if Disjoint A (G i) then 0 else x i

def sigma (A : Finset V) : K :=
  ∑ i ∈ J, if A ⊆ G i then x i else 0

/-- Only subgroups of one bounded group are needed. -/
def value (q : Finset V → K) (A : Finset V) : K :=
  ∑ B ∈ A.powerset, coeff q B / mu J G x B

@[simp] theorem mu_empty : mu J G x ∅ = 0 := by simp [mu]
@[simp] theorem value_empty (q : Finset V → K) : value J G x q ∅ = 0 := by
  simp [value]

theorem value_drop (q : Finset V → K) (A W : Finset V) :
    value J G x q A - value J G x q (A \ W) =
      ∑ B ∈ A.powerset, if Disjoint B W then 0 else coeff q B / mu J G x B := by
  have eq : (A \ W).powerset = A.powerset.filter (fun B => Disjoint B W) := by
    ext B
    rw [mem_powerset,mem_filter,mem_powerset,Finset.disjoint_left]
    constructor
    · intro h
      exact ⟨fun a ha => (mem_sdiff.mp (h ha)).1,fun _ ha => (mem_sdiff.mp (h ha)).2⟩
    · rintro ⟨s,d⟩ i hi
      exact mem_sdiff.mpr ⟨s hi,d hi⟩
  unfold value
  rw [eq,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl (fun B _ => ?_)
  split <;> simp

/-- Exact Poisson equation, over either the reals or the rationals. -/
theorem drift (q : Finset V → K) (z : q ∅ = 0) (A : Finset V)
    (h : ∀ B ⊆ A, B.Nonempty → mu J G x B ≠ 0) :
    ∑ i ∈ J, x i * (value J G x q A - value J G x q (A \ G i)) = q A := by
  simp_rw [value_drop, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl ?_).trans (recover q A)
  intro B hB
  by_cases hb : B.Nonempty
  · have eq : ∑ i ∈ J, x i * (if Disjoint B (G i) then 0 else coeff q B / mu J G x B) =
          mu J G x B * (coeff q B / mu J G x B) := by
      conv => rhs; lhs; unfold mu
      rw [Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      split <;> simp
    rw [eq, mul_div_cancel₀ _ (h B (mem_powerset.mp hB) hb)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hb]
    simp [z]

end DD.Clock
