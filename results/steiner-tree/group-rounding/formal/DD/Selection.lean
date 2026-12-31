import DD.Balance
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup

namespace DD.Clock
open Finset
variable {V I K : Type} [DecidableEq V]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every order entry records its *actual* set of still missing leaves. -/
inductive Order (J : Finset I) (G : I → Finset V) :
    Finset V → List (I × Finset V) → Prop
  | done : Order J G ∅ []
  | take {i S t} : i ∈ J → ¬Disjoint S (G i) → Order J G (S \ G i) t →
      Order J G S ((i,S ∩ G i) :: t)

def expense (q : I → Finset V → K) (l : List (I × Finset V)) :=
  (l.map fun ij => q ij.1 ij.2).sum

variable [DecidableEq I]
variable (order : List I) (G : I → Finset V) (x : I → K) (q : I → Finset V → K)

def qualifies (S : Finset V) (i : I) : Bool :=
  decide (0 < x i ∧ ¬Disjoint S (G i) ∧
    q i (S ∩ G i) + potential order.toFinset G x q (S \ G i) ≤
      potential order.toFinset G x q S)

def run : ℕ → Finset V → List (I × Finset V)
  | 0, _ => []
  | n+1,S =>
    match order.find? (qualifies order G x q S) with
    | none => []
    | some i => (i,S ∩ G i) :: run n (S \ G i)

variable {G x q} {U : Finset V}
theorem run_spec (h : Cover order.toFinset G x U)
    (z : ∀ i ∈ order.toFinset, q i ∅ = 0) (n : ℕ)
    {S : Finset V} (sub : S ⊆ U) (ns : S.card ≤ n) :
    let l := run order G x q n S
    Order order.toFinset G S l ∧ l.length ≤ n ∧
      expense q l ≤ potential order.toFinset G x q S := by
  induction n generalizing S with
  | zero =>
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero ns)
    subst S
    exact ⟨.done, le_rfl, by simp [run,expense]⟩
  | succ n ih =>
    simp only [run]
    cases eq : order.find? (qualifies order G x q S) with
    | none =>
      have se : S = ∅ := by
        by_contra hne
        obtain ⟨i,hi,ha⟩ := affordable h z sub (nonempty_iff_ne_empty.mpr hne)
        have yes : qualifies order G x q S i = true := decide_eq_true ha
        exact List.find?_eq_none.mp eq i (List.mem_toFinset.mp hi) yes
      subst S
      exact ⟨.done, Nat.zero_le _, by simp [expense]⟩
    | some i =>
      have h1 := List.find?_some eq
      rw [qualifies, decide_eq_true_eq] at h1
      obtain ⟨_,hit,budget⟩ := h1
      have m : i ∈ order.toFinset := List.mem_toFinset.mpr (List.mem_of_find?_eq_some eq)
      have lt : (S \ G i).card < S.card := by
        apply card_lt_card
        refine ⟨sdiff_subset, ?_⟩
        intro a
        exact hit (disjoint_left.mpr fun _ hs hi => (mem_sdiff.mp (a hs)).2 hi)
      have le : (S \ G i).card ≤ n := by omega
      obtain ⟨good, size, cost⟩ := ih (Subset.trans sdiff_subset sub) le
      refine ⟨.take m hit good,Nat.succ_le_succ size,?_⟩
      apply le_trans _ budget
      simp only [expense, List.map_cons, List.sum_cons] at cost ⊢
      exact add_le_add le_rfl cost
end DD.Clock
