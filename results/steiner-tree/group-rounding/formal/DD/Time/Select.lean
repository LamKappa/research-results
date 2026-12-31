import DD.Time.History
import DD.Selection
import DD.Purchase

namespace DD.Time
open KSum BT
variable {V E I : Type}
section
variable [DecidableEq I] [DecidableEq V] (L : List I) (G : I → Finset V)
  (x : I → ℚ) (cost : I → Finset V → ℚ)

def best (S : Finset V) := L.find? (Clock.qualifies L G x cost S)

def emit (S : Finset V) :=
  (best L G x cost S).map fun j => (j,S ∩ G j)

def contract (S : Finset V) :=
  ((best L G x cost S).map fun j => S \ G j).getD S

theorem same_order (n : ℕ) (S : Finset V) :
    Clock.run L G x cost n S = history (contract L G x cost) (emit L G x cost) n S := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [start,Clock.run,←ih,contract,emit,best]
    cases h : L.find? (Clock.qualifies L G x cost S) with
    | some => rfl
    | none =>
      change [] = Clock.run L G x cost n S
      cases n with
      | zero => rfl
      | succ n => rw [Clock.run,h]

end
theorem purchase_eq [DecidableEq E] [DecidableEq I] [DecidableEq V]
    (p : I → Finset V → Finset E) (l : List (I × Finset V)) :
    bought p l = l.toFinset.biUnion (fun q => p q.1 q.2) := by
  induction l with
  | nil => simp [bought]
  | cons t l h => rw [bought,h,List.toFinset_cons,Finset.biUnion_insert]

section
theorem power {Γ : Scope} {n : Γ.I → ℕ} (hn : Fast Γ n) (sn : Small Γ n) :
    Fast Γ (fun i => (-1:ℚ)^n i) := by
  apply hn.iter sn (fun _ j => (-1:ℚ)^j)
  · exact (Fast.const (1:ℚ)).congr (fun _ => (pow_zero _).symm)
  · refine ⟨_,Poly.const (size (-1:ℚ)+size (1:ℚ)),?_⟩
    intro i j hp
    clear hp
    change size ((-1:ℚ)^j) ≤ _
    have k : (-1:ℚ)^j = 1 ∨ (-1:ℚ)^j = -1 := by
      induction j with
      | zero => exact Or.inl (pow_zero _)
      | succ m h =>
        rw [pow_succ];rcases h with e|e <;> simp [e]
    rcases k with e|e <;> rw [e] <;> omega
  · intro Δ u j _ _ h
    exact (h.qmul (Fast.const (-1:ℚ))).congr (fun _ => (pow_succ ..).symm)
end
end DD.Time
